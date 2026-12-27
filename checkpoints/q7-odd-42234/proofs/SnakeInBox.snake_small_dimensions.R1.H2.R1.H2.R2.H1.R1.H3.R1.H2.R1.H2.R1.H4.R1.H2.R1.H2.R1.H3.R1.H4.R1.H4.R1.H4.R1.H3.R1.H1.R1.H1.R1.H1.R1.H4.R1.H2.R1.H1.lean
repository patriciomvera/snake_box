import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2470466 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 15704662122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 15101321375)) (node (node (lf 1433745) (lf 3506497) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 2214797321) (lf 3539313) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 138553766936676) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 8389435437)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 8120770585) (lf 141304224522429))) (node (node (node (lf 873787397950718084) (lf 3457315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335525) (lf 14630469656) (lf 101716168335525) (lf 101716168335525)) (lf 11806208974138999439392) (lf 141302345490653)) (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 99135754491495030974873608) (lf 66527500738601)) (node (node (lf 2214830107) (lf 3391869) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 139654889193596) (lf 104465886920854) (lf 104465886920854)) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 93469629776035) (lf 12483354682) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 53332555817045) (lf 17114587327))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 123156577386536) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 6913024067)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 13422690376) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 1117020816129425608)) (node (node (lf 14832345237) (lf 139269) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 5704933395) (lf 7584161841)) (node (node (lf 125906229436579) (lf 1106032) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 3162371))) (node (node (node (lf 1417349) (lf 3522871) (lf 1417349) (lf 1417349)) (node (lf 3288703019) (lf 126455917625396) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 61029942616163)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 128657491050586) (lf 1482805) (lf 1482805)) (lf 663629) (lf 130857655943338)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 864792845495992488) (lf 120960574849172) (lf 2089213)) (node (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 8265136760400524181660) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3293461) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 16644186232) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 14967070879)) (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (lf 56630151012419) (lf 66527500755045)) (node (node (lf 32437539397651) (lf 3473779) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579666835947558) (lf 136354877866086) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 69826572574827)) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 52233044189211) (lf 210015244632158))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 15704342552) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 141302345474257)) (node (node (lf 5570207763) (lf 3227987) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 2214830101) (lf 3506557) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 62128917192781) (lf 140203773452495)) (node (node (lf 29140078370853) (lf 13422878792) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 51133398294605) (lf 141304358969569))) (node (node (node (lf 756683911430455428) (lf 3211569) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664867) (lf 11275206696) (lf 96218878664867) (lf 96218878664867)) (lf 5033746499) (lf 106993846205060452603936802)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544912) (lf 119860995244116) (lf 864788446912544912) (lf 864788446912544912)) (lf 129206375243971) (lf 1117020815994978472)) (node (node (lf 2214846487) (lf 196613) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 1744981) (lf 811059)) (node (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 918828892453732484) (lf 3506491) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 138550545711156) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 13208364209916567371846)) (node (node (lf 10256632915856606773254) (lf 3391851) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11363446580124630417428) (lf 139652607492186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 7584178221)) (node (node (lf 12819095703) (lf 14630469637) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 1622166) (lf 2089195)) (node (node (lf 88859811120685952352403462) (lf 13422960712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705567) (lf 1826911) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 17046839422) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751483038) (lf 1843297)) (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 15503794375) (lf 62129454243881)) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 136355146301546) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 69826572574799)) (node (node (lf 2886000675) (lf 196615) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 12765570287955625000986) (lf 1720444884026638398))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 17046683672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 9445746397716005126304)) (node (node (lf 5570256915) (lf 3424597) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 1044949476249747592) (lf 128108608659625)) (node (node (lf 6241361941) (lf 3408255) (lf 6241361941) (lf 6241361941)) (lf 66524816023607) (lf 123709085573325) (lf 1076488969238724782)) (node (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 68725718605853) (lf 141304224751809))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 100067638165556) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 13134550210374361710628)) (node (node (lf 83418980732527781374738436) (lf 3195235) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 128657088397396) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 7181459531)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 6241820693) (lf 206716307046456)) (node (node (lf 8412526040113757855876) (lf 1187864) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244535) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 253959) (lf 3211583) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 109963377180726) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 13208364209366475784230)) (node (node (lf 819742003734659206) (lf 3285391) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 15033303136) (lf 103916265447573) (lf 103916265447573)) (lf 14832738501) (lf 8389484621)) (node (node (lf 35736342749213) (lf 15301640197) (lf 35736342749213) (lf 35736342749213)) (lf 34638576115739) (lf 8120967253) (lf 1925307)) (node (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 96114251527134608856825886) (lf 69825498701903) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 12482723864) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356260913) (lf 6510321745)) (node (node (lf 1187977) (lf 3195211) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 66528037642341)) (node (node (lf 837756402579759250) (lf 3539321) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954168998) (lf 16912449648) (lf 104465954168998) (lf 104465954168998)) (lf 16040714443) (lf 69826438324303)) (node (node (lf 87650737709102135901454371) (lf 12080021511) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 14967087323) (lf 141304358887647))) (node (node (node (lf 319495) (lf 3506473) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 7181475939)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 123158724870216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 10805813397) (lf 3539327) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 1008921229322190992) (lf 7584211025)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 68725987057741) (lf 1157564759124410560))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 127558718357668)) (node (node (lf 117110136348821) (lf 3391845) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 139652204838996) (lf 3691405347) (lf 3691405347)) (lf 5436448843) (lf 61030076801067)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 14765695172) (lf 17181909176)) (node (node (lf 30239724216359) (lf 12080783412) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 139103322218701) (lf 3514795))) (node (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 3825410071) (lf 3408241) (lf 3825410071) (lf 3825410071)) (node (lf 103366442524820) (lf 126459138850916) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 7584129069)) (node (node (lf 53330676293661) (lf 15704342533) (lf 53330676293661) (lf 53330676293661)) (lf 11584825526706189451290) (lf 8120868889) (lf 8389369917)) (node (node (lf 127005338427555) (lf 15302008932) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 12913153249393756454942) (lf 3326223))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 8486322021408760414342) (lf 917521) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 140202833862863)) (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 138550679928886) (lf 3288719399) (lf 3288719399)) (lf 43435608825923) (lf 130857387475110)) (node (node (lf 84626873552489231146975240) (lf 3359091) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 30239992635415) (lf 139653278580836) (lf 30239992635415) (lf 30239992635415)) (lf 7449731147) (lf 13429734147099646853164)) (node (node (lf 123708011454621) (lf 16644087928) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 1549304248150851608) (lf 140754468700348))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 15033171992) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 123710025212065)) (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 53331750412365) (lf 140203773485287)) (node (node (lf 1351717) (lf 12885426183) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 53332555817037) (lf 1153061708313116862))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 125355600674856) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 6913024035)) (node (node (lf 29139004465171) (lf 3342685) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783081) (lf 136352864600136) (lf 106114751783081) (lf 106114751783081)) (lf 113813212455107) (lf 1117020816129425576)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 6107586627) (lf 7583965233)) (node (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3187075))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 128654940913716) (lf 3020251173) (lf 3020251173)) (lf 97926090784102505085681668) (lf 61029942616103)) (node (node (lf 30238247673875) (lf 3424615) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538930286613) (lf 14630649946) (lf 33538930286613) (lf 33538930286613)) (lf 630853) (lf 7584178277)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 1116998273120780468) (lf 14966907031) (lf 2072811)) (node (node (lf 56628540203047) (lf 12885426193) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 9298167940976811278492) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3162391) (lf 548899) (lf 548899)) (node (lf 31338833174565) (lf 16912449553) (lf 31338833174565) (lf 31338833174565)) (lf 7084410014100092207262) (lf 17114587343)) (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 12027628456416746422278) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 138553901154406) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 69826572574823)) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 51133398278171) (lf 210015244632126))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 128105521225897) (lf 917528) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171361) (lf 1153045214564942032)) (node (node (lf 1812127763) (lf 3277139) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 1044949476249747652) (lf 66527500509225)) (node (node (lf 4093911069) (lf 3539325) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 68725718605909) (lf 141304358969537))) (node (node (node (lf 900799099506311300) (lf 3309873) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 136350717116456) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 1876069)) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912512144) (lf 123159530176596) (lf 864788446912512144) (lf 864788446912512144)) (lf 120410416439491) (lf 1925227)) (node (node (lf 4228128799) (lf 1089560) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 5704933397) (lf 679987)) (node (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 123709890977949) (lf 3252619))) (node (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (node (lf 401453) (lf 139650057355316) (lf 401453) (lf 401453)) (lf 125907571876035) (lf 13208364209916567371814)) (node (node (lf 10671546515) (lf 3457387) (lf 10671546515) (lf 10671546515)) (node (lf 11363464594523139899412) (lf 125359358771296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 8389484645)) (node (node (lf 14966579351) (lf 14630821978) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 14899789974) (lf 2089179)) (node (node (lf 96218610196643) (lf 14227767313) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 53332690034767) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 11274616856) (lf 57728185999397) (lf 57728185999397)) (lf 9371810785588483047582) (lf 6510338141)) (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 66527500755017)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 16040730831) (lf 69826572574767)) (node (node (lf 3422871587) (lf 1105944) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 12765570287955624935450) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695649) (lf 1153045214564843680)) (node (node (lf 82814444134824463330082835) (lf 3178841) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249731208) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3441023) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 123709085573321) (lf 1144045712696787118)) (node (node (lf 88255274378863047984037892) (lf 15033171975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 53332555767885) (lf 141304224555201))) (node (node (node (lf 368669) (lf 3473717) (lf 368669) (lf 368669)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3228003) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 14227996756) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 7181459499)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 5704818709) (lf 141303956185273)) (node (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 123709890928845) (lf 3416479))) (node (node (node (lf 385031) (lf 3277119) (lf 385031) (lf 385031)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 136354475212896) (lf 101716973625493) (lf 101716973625493)) (lf 990906280989769924) (lf 8389484589)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051498) (lf 6510256153) (lf 1794235)) (node (node (lf 127005338443943) (lf 15033171985) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405495) (lf 69825498701855) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 12885426200) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779568176) (lf 6510321697)) (node (node (lf 1319057) (lf 3244363) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 62129454227529)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168982) (lf 17046683760) (lf 104465954168982) (lf 104465954168982)) (lf 14966972615) (lf 69826438324271)) (node (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 14967070923) (lf 141304358756543))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 6778806339)) (node (node (lf 84672462880915) (lf 3391835) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494582086001678942224) (lf 125357748158536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033081278531) (lf 136904835899561)) (node (node (lf 12684894365) (lf 57349) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 1008921229187940496) (lf 7584210993)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 68725987057693) (lf 1157564759124213952))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 15369535652)) (node (node (lf 810733704834072708) (lf 3424613) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405331) (lf 123159932829786) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 58830516477995)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 14765695124) (lf 16712007864)) (node (node (lf 56628003282983) (lf 12214255633) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 139103322218653) (lf 3547567))) (node (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (node (lf 12684992677) (lf 126456051843126) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 130857454854342)) (node (node (lf 2214797333) (lf 3441009) (lf 2214797333) (lf 2214797333)) (node (lf 101167217803412) (lf 128658162139236) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 8389533773)) (node (node (lf 53330676293657) (lf 15704563818) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 8120967241) (lf 208915598639164)) (node (node (lf 127005875298467) (lf 15435874321) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 15101321435) (lf 3391763))))) (node (node (node (node (node (lf 548871) (lf 3227925) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 1187952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 14967070927)) (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 1908841)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (lf 6375989319) (lf 1957999)) (node (node (lf 864779649745649808) (lf 16912449541) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026797) (lf 12691900407449651839000) (lf 2089087))) (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 15301640216) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 141302345490641)) (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 66528037642313)) (node (node (lf 4093878299) (lf 3441021) (lf 4093878299) (lf 4093878299)) (lf 35737953558581) (lf 62127843434569) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 12886007872) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 68725987057755) (lf 141304359002361))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 126455112319016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 7181459523)) (node (node (lf 46731190509587) (lf 3211615) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766697) (lf 138551887888456) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 1049465172316979368)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 6107586579) (lf 13577312605488242360368)) (node (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 12080513076) (lf 4094009387) (lf 4094009387)) (lf 97926681079912863791333380) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782372) (lf 136354072559706) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 761933) (lf 8389533803)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 1116998273120780456) (lf 1818822) (lf 2072795)) (node (node (lf 88858040197222780681601030) (lf 12886089792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705591) (lf 9298154428528259072156) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061863) (lf 16912621692) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588751548590) (lf 17114587295)) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 13490512067) (lf 66528037642343)) (node (node (lf 50031738740763) (lf 3375481) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 139653412798566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 62129856897103)) (node (node (lf 2885984291) (lf 139271) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 52232909905947) (lf 210015244501054))) (node (node (node (lf 1122437) (lf 3211559) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 16643981336) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728441) (lf 1013431976714698912)) (node (node (lf 5570224147) (lf 3375445) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622121) (lf 12885819456) (lf 35737416622121) (lf 35737416622121)) (lf 936859236700815496) (lf 136904835916005)) (node (node (lf 6241394717) (lf 3359103) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 101553310987325458780586000) (lf 1144045712696983758)) (node (node (lf 55528894308389) (lf 14228185172) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 51133398294557) (lf 141304358772929))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 6778806309)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446778294416) (lf 125358553464916) (lf 864788446778294416) (lf 864788446778294416)) (lf 129206509461699) (lf 7449960523)) (node (node (lf 6375612447) (lf 11274616837) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 121510733455565) (lf 3260675))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 368677) (lf 102266795671606) (lf 368677) (lf 368677)) (lf 117111747289283) (lf 13208337187768711561254)) (node (node (lf 12282159251) (lf 3309933) (lf 12282159251) (lf 12282159251)) (node (lf 11363464596172608667668) (lf 126458870415456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 7181475917)) (node (node (lf 14966841503) (lf 15033171973) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 14899789974) (lf 2089147)) (node (node (lf 100616656707747) (lf 14228267092) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 69825498701915) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 12080021528) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371806279240076607646) (lf 6510338129)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 15503777987) (lf 66527500754985)) (node (node (lf 87421711769747) (lf 3473785) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 13893198023) (lf 69826438324327)) (node (node (lf 6644097059) (lf 11274616839) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 12765561280206010400794) (lf 17249067231))) (node (node (node (lf 73735) (lf 3424553) (lf 73735) (lf 73735)) (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 1153045214430625952)) (node (node (lf 10134659219) (lf 3277145) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 50033081294923) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3473791) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 123709085556937) (lf 1144045712428351662)) (node (node (lf 88255274414894044026257412) (lf 15301640199) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021021) (lf 68725987057749) (lf 141303956119745))) (node (node (node (lf 630813) (lf 3506485) (lf 630813) (lf 630813)) (node (lf 129204361715875) (lf 105565196386356) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 15571132612)) (node (node (lf 117108525670547) (lf 3260771) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 1053962173398221003) (lf 7181262891)) (node (node (lf 4228112407) (lf 12214255621) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 12544200348022960848916) (lf 17181909224)) (node (node (lf 30239321546787) (lf 11275477032) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 139103322218709) (lf 3449251))) (node (node (node (lf 647175) (lf 3309887) (lf 647175) (lf 647175)) (node (lf 12684992683) (lf 119858981978166) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 131407277777063)) (node (node (lf 1677910037) (lf 3342703) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 8389533797)) (node (node (lf 53330676293663) (lf 15435874309) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051482) (lf 8120868937) (lf 1144052859522465978)) (node (node (lf 127005875314855) (lf 15033573472) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405487) (lf 69825364451407) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 13422362648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568160) (lf 12986944728738600452128)) (node (node (lf 1450129) (lf 3342667) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 5436416071) (lf 62129454227497)) (node (node (lf 981886983952629915) (lf 3219847) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167352037526) (lf 138555109113976) (lf 101167352037526) (lf 101167352037526)) (lf 16040714439) (lf 69826438291535)) (node (node (lf 11476967587) (lf 12214255623) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 999920078253801626) (lf 17114718431))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 116559507521576) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933327044768) (lf 6778806307)) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 126457259802696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979639883) (lf 128108474212521)) (node (node (lf 14832378013) (lf 1105925) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 6107603027) (lf 62129856913489)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 68725718556749) (lf 1157564758855778496))) (node (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 1053944578930204834) (lf 123157382692916) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 127558718357668)) (node (node (lf 954848892909928580) (lf 3457381) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 13355938164155175485482)) (node (node (lf 10805829783) (lf 12885426181) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 14295793812) (lf 140754200363192)) (node (node (lf 56628540153895) (lf 12215001142) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 139103053717709) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 3440961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 846773498580123812) (lf 128655075131446) (lf 846773498580123812) (lf 846773498580123812)) (lf 8412634141899923931268) (lf 130857454854310)) (node (node (lf 1677893641) (lf 3457393) (lf 1677893641) (lf 1677893641)) (node (lf 103366241058964) (lf 15301738596) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 8389533741)) (node (node (lf 87045020344130017658339344) (lf 917509) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12550758555) (lf 6510157849) (lf 17249050845)) (node (node (lf 127005875364007) (lf 15436226662) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 15101321423) (lf 3490067))))) (node (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 17114587355)) (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 62129454243941)) (node (node (lf 50029859676187) (lf 3424627) (lf 50029859676187) (lf 50029859676187)) (node (lf 93694038668630720082395158) (lf 15435956326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449731143) (lf 62129856929895)) (node (node (lf 1008894837821505680) (lf 16912523388) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026781) (lf 1794139) (lf 69826438225983))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 15435874328) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389089) (lf 123710025113761)) (node (node (lf 3422724115) (lf 3162451) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 66528037642281)) (node (node (lf 6241361947) (lf 3473789) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 62128917192783) (lf 131407411994799)) (node (node (lf 55528088969251) (lf 13422362631) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 53332555816989) (lf 141304359002337))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 128654135607336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 7181459491)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 797232803100295312) (lf 139651399532616) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410282221763) (lf 1117020816129196200)) (node (node (lf 2214846491) (lf 1187973) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 12470404363979179180050) (lf 811091)) (node (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 123709890977997) (lf 3219847))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 368683) (lf 136351522422836) (lf 368683) (lf 368683)) (lf 97926681115943859833552900) (lf 56631493189671)) (node (node (lf 10256524826167014998022) (lf 3539303) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11363464596172608782356) (lf 138553095848026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 7584178253)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764072) (lf 1818774) (lf 2072763)) (node (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705583) (lf 9298167940976408625308) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 17046683665) (lf 31339370061861) (lf 31339370061861)) (lf 9371810785588751548574) (lf 9371954918371161129118)) (node (node (lf 927837191354318982) (lf 3342663) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 13893181639) (lf 62129454243913)) (node (node (lf 50031738707987) (lf 3408249) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 15704391786) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 62129856897071)) (node (node (lf 6644080675) (lf 1187975) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 12765570287955625001034) (lf 1720444884026638398))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 16912449560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 1153045214564941984)) (node (node (lf 3422773267) (lf 3391829) (lf 3422773267) (lf 3422773267)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (lf 1044945627757707400) (lf 128108608659657)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 101553901283135817486237712) (lf 1144045712696983726)) (node (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 68725718605901) (lf 141304224751841))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 139649252048936) (lf 102815948431523) (lf 102815948431523)) (lf 6644392003) (lf 7047258149)) (node (node (lf 83417800140907063963435012) (lf 3162467) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 126458065109076) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 7449960491)) (node (node (lf 2080595991) (lf 11275378728) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 46734814781461) (lf 2039929)) (node (node (lf 8412526040113556504708) (lf 196625) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 139103053766869) (lf 3326211))) (node (node (node (lf 647185) (lf 3162431) (lf 647185) (lf 647185)) (node (lf 499757) (lf 105565330604086) (lf 499757) (lf 499757)) (lf 125907840311491) (lf 13208364209916567142438)) (node (node (lf 12282224791) (lf 3342701) (lf 12282224791) (lf 12282224791)) (node (lf 103916265447589) (lf 128657893703776) (lf 103916265447589) (lf 103916265447589)) (lf 14832771277) (lf 7181475885)) (node (node (lf 1318945) (lf 15033475168) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 6510256201) (lf 1925339)) (node (node (lf 127004935774371) (lf 14630469649) (lf 127004935774371) (lf 127004935774371)) (lf 96111964126363120197550110) (lf 53332690034719) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 12214255640) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 6510338081)) (node (node (lf 663569) (lf 3162443) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 12483166266) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 57731273269289)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 16643981424) (lf 105015642742935) (lf 105015642742935)) (lf 14966972619) (lf 61030076833839)) (node (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 12765570287405265141786) (lf 17249067199))) (node (node (node (lf 188423) (lf 3457321) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 6913040483)) (node (node (lf 10403094675) (lf 3293529) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 119860189937736) (lf 62126769446953) (lf 62126769446953)) (lf 50032947060803) (lf 128108608430249)) (node (node (lf 14832345243) (lf 3506559) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 941365585509941392) (lf 7584211049)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 53332555767837) (lf 1157564759124410592))) (node (node (node (lf 630829) (lf 3522869) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 109963242962996) (lf 837765199746654370) (lf 837765199746654370)) (lf 111063963566275) (lf 15571132580)) (node (node (lf 117110136283283) (lf 3375461) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (lf 1053962173263995074) (lf 61030076801099)) (node (node (lf 6375596055) (lf 12214902838) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 56627600613411) (lf 12080021521) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 123709890928797) (lf 3482023))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 123157516910646) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 2214797335) (lf 3375473) (lf 2214797335) (lf 2214797335)) (node (lf 103366442524836) (lf 139653010145376) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 7584129101)) (node (node (lf 35736342732825) (lf 15436128358) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455803985946) (lf 5704851481) (lf 2072701)) (node (node (lf 100617059360931) (lf 15301640209) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 69825364451359) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 14227767320) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238511067168) (lf 123710025212113)) (node (node (lf 1712273) (lf 3457359) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 66527500738633)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 139654620758136) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040845519) (lf 69826438291503)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 1810525) (lf 17114718399))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 119858042454056) (lf 58827831877675) (lf 58827831877675)) (lf 9445602263833815416992) (lf 7181492323)) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645356941328) (lf 128656283091016) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 12684861589) (lf 1089543) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 5704933443) (lf 7584161873)) (node (node (lf 125905692565667) (lf 917511) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 68725718556701) (lf 1157563659344150720))) (node (node (node (lf 1679505) (lf 3473719) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 1892455)) (node (node (lf 954862087519248516) (lf 3359079) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 630859) (lf 131407411765419)) (node (node (lf 12819112095) (lf 12885991488) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 56628003266595) (lf 12482723857) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956079) (lf 139103053717661) (lf 3211529))) (node (node (node (lf 1302673) (lf 3473729) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 12214730806) (lf 1433647) (lf 1433647)) (lf 8412670172895966150788) (lf 127558852591782)) (node (node (lf 3825410069) (lf 3482023) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 8389435469)) (node (node (lf 87046200935750735069642768) (lf 1089648) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 8120967193) (lf 17249050813)) (node (node (lf 6715398561535624495238) (lf 15704342545) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 17114603743) (lf 3522835))))))
set_option maxRecDepth 524288 in
private def p2470466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa401387d713121e6c6138c0917d226123ebc7d712a220dc4a68bef12ea2e8c63c483786ae1d6c35f896112fa15f44b68c150f5e26123ebcb9306a21d6c34281d30052009463b894d043620c43ee892d17c21e32181c7d7187e03e407b80e1060626246148836860703e40708c4106062e623ebc0f901ee03843eb8c3f87a20f744ac876d1311308659f877a8faf00a40138c21131230e43d48c2712ea25b44c2897d0afa25843eb894d185a2fa64a88399083a316c17647d7805200945f481dd0fad30c66188834984330fc4a882cf184131e64b687af130a30544be4c218052009c2b385e9184130fe014802518ee25344be82b7083e21e443e87dd0faa24b441a8c3f043e1aa44b04bef97de24b44be87dd056e21e420f4c77805600a45e586850d761ad44be897112ea1c2c31b878b125a1f7446b865098eb11e432d4c73805600a45da4b3f967e2142638c70b18df18dc3344c6d8c6e19b2635c6370e161a1c3354c6987e60c6a633c1f50cf931960158029004a1d643aa835706aa1a1435986b9129a25744be897512e20adc31b821f0ca223644194c63892219ea630c2a3011d317e3e9887b083931761a8875898b7314c43d4c5989fa1e2260cc029004a31644b0857d12da2fc43ac868506be306262cc75518af00a401286850d7e306262ac35b0eb1314e491884e98a315a42b384910bd225d461bcc370f11313e2fd8566973700a40138b9b0eb12f0e5e18989185630a44c04bc3989e26042bf858112da25840e98943127a15a42b3851b092217a43008975011e07744a682c30f1a24b43ee884d121a00a4013875105d21a143448951178625c2627c029004e159c2f4875906b630844a84c3997ba15a44b684911871236649188d8989b00a401287590eaa0d6c1af868512a22534167821b0612312e5a78830985f15a4248897503ba25346178c4986be1d6a409c8cd1025311e59e870b178131162be858112da1ed44c0483798562604014802517ba1d544b686850afa258435f897d129a1f5e10d82b7106e1f5c20f4c4398661d42620c5670eb21d542f486850f1a00a4012892d12661f743ea883110ba086c184894d059e0d744a84ba38afa2e8a61fcbef0f1a25d42f48c3d892215aa338c7150ce130ee2e98c1b88e6156242cc859125e21e25ccc5670eb21d542f48c1b173130e62be896098531d5461789610afa30a2617c1d3172230ba488c7d5122130de5df8b3c986b211c40ac91b10291e6e3cd856698672444618c91310f92e660148027106221345cc4c2f92ea1afc0ee894c985b1afc5e54c2b8afe30a65ee896c984f1e9c3d2896d0afe2602612c78d0a121e2a611c07d02261fc440bc91d102d2e66611894d06ba2e62611c6850052009410f82b712f930861748c1f98362132261c4c308ad3076388878898371f74496878c9833086c4a64c158052009c1cc82ed109a30544274c17906e106c3ebc7d710fd30563ee87d3125a21ec3c58c138e76106a608c1c7181f1af432b4c0d922a2dbc3354c0b88f201a2604c3510635301e1c4877a980b1f5c41b4c038e9a21344978902980311b42ac4bff8d6a2ff61af875697f7067412c4bf98bd21e225fbc77b17eb243c5f9c92312412fc63da875496f72dec4964bef8f161c2c4be4bed8c02159a5f5c35b0ead2fa6348897c97cf2d3c4264be58fa623825f1c5ed0f192f862f4856697bf0d3418d4bdd8bfe159a5d9cbb3106d2f6e0e3865697b31c1433e4bd78fb6215a5eac7dd125a1e2a5e9c3bd00d12f464878923109e0ba25e7c34f06392f363d88758915f248c4574bcb86ba1d6a5e4c651178f23744294bc588ee19725e1c359038e08c25e0c78b177f24345dec92f12592eee5c5890c977316943bd4bb7890e19a25dac6370ca12ece47f8914905f242c4174bb186aa1d5a5d7c37310c71f744314bab97560c825d6c943127a0d5418f83fb07f2023a5d5c943127a1014201808e97530b445d3c029004e0ba25d2c3550eb12e8e4b08ba1892215a25cfc4810ad12e7623b84b28fb31f6441c4b9b86b62e661748950912b1ab43aa47d98fb222525cbc4910cfd2236485888c972b18fc3a64b7796ee213a5c9c35106392e4624886b30cfd2e3e40d884391e2210a5c6c2d1071e0b925c5c92f11bd2e263d48758970f0edc0344b85859e24b449987dd0faa213443c885d05ce1074079830a970314745c04b838e5614740474b81854e023a5bfc70715d92df646f8b7b925e20c25bcc51d0ac92dde491890e96eb288c0658a5c96e70c243358b7190be2dbe47f88e496d71f8c5b548dd8fae23725b6c1dd06112dae37c805896d312042b24b678f8a00325b2c6bf0ea92d8e32d86550d76072a5b0c4590ab92d7e3f88b5d80b22d6e3e387e496b31c1c3354b578dc62bba5aac7c3018e1f063e0800c96a7003402c87c112361f8a5a8c309121a2d3e4978858969b1fbc48d88a096970f943c54b49892215925a3c1e103c62d16006807d0f8a24743f84b438fe201f25a0c6f515e12cfe3ea8924967b1a343a84b3b83ea19fa59cc1a30cb52cde238865a966b1a643a84b3388ee196a598c47715712cbe23b8654965b29843468a6496570cf45374b29959e1a345694b2781b201a44e889dd065e2792592c32b06622952591cb2315fe2c243438b1696472c8c57c868d15f92c8e3448699160d) (q (ReplayFast.packedGroup 6 0x35c0784cd9921e2cf2668c0e1061532fe3568656973b1eac04e809b07fa0d5421e4b7b871e1dea3eec9e90fab027c04c8b9c8fa7337c3ea87d30eb228223e9c7d313ba32fc6688a0d14222dec2f48cd90fb91f5666f87d313ba32fc6688a0d14222dec2f483230faa28243eeca050dea27e467587dd125a1e341f28cda99d7027c04c890d0ea21a1450286a5173a27a23eac9dd0eaa1a143ea8569090233944fc86ad0d7628144fe89d50e160774674c78919cf32c43374c7f8c6e31fa3eac7550646277407087d513f2339637a8a048fab1a1435686bb140a27f44ea870b03ba1e2449987d510ba238c18687490cd5337e65f808300fe337a671c92d19bb24bc47b4cd9866e274266bcbab0ef5332e66589f48fa7281465f8cd1141a33745048a110bd2167c66c862119c60c8c67289e5069a0d4c4ec89d50d4e1d44486890f0fba1f4c49689210ef6335c1c789e099cb33943ee892d0f1a335c1eb89e099cb0c8c486891f0ea2316435389d9069e2752671c09d0136338c49687dd123e1dec1c086e5087e28044f2877107122782671c09d01361e3466b83cf13c210f41eb89e499c31a943a84cd9997e020c03f8cd899bb32fc041807f19ba1d6466fc62119b1337665f8a1119a228342f4859f06aa0d444f289d907321dec48f87dd125a1e341eb8cdb93c2335c5024cd98b32183a66bcc9319ab1dc45004cd38dea27e2668cb7b010601fc2e785d50c1d333e3838ccd8c7e19a2665c57f13a12e7e0708b9e99930b3c1724cc7817a2d82662c0e10ad1330e06b82fc99830d244e84cbf80b6017c2ff86070ec2178a65ec57b13d12dee02f805b16f617fc30385e0997706b43284b7b80be016c5bd85990bc132e624889fc996f027c04c8cad89221acc2584ca58ae6274264fc0cb05d1325e0ee866a96f7284464f89ed0bd2167c31085fb13e214f46528a090eb21d5465689fd16f6276465c8c9713aa1afc65b4c97940a081c4fe89f90c6e1a1464b86c497cb07743a6866b17ca241264bc70b013e02644e880cb0f1224b449987dd0faa22b44718555192e19a265cc6b9196f27a42bb89d0996b0c24659c9331937244c42e4b7b8646317462a835d13ba27444f289d507ba32cc4fc86b913d22814022870b19362dec3c94cb383ba0f743428637140a1c2c3c7866b196324cc657c91311c532b63aa86ad195728144fc86e311af1d8c50045538e9a240c3ee884d11ae0ba42a9865099530d0c4e84ca787ae1d9c4f04ca593da328e2bc89d09943016c4a380ed01b9327e02f805b0bce17ec2f24c9d83ba27525dac1ad1769326e34286ad13fa28140ee8c99856e087264bc459090212b264ac35513c92f9e5f3830a99271c243c44c9186ba1d5a647c1fb0d0532360fd867e99170f5c5f14883927210743edc7db1105322638a8668990f0b5c1854c8586a20bda641c7150cd532061e8830a98ff07743364c7d87020bda3e2c91d0f892d9e0bd84208f8f1f1c22e8b6696bf2d7c03e4c7b859e0c2a63cc0c905cd31de1c1841c98e70cf4168838305c9319635b867a8fc71f8c02c47c38dc628123e0c7c30f8131661cc877a98af032c17348f380fa1c843fb88c711e508fe11f82430b22163c085810f097e12e45a9489787ae1e3a1e3c91b112d0f161e38063078931463bd891f0fba24b45a54c4d870210fa5e9c3bf17a53116276865498830d4c18c4c3f8306176c3174c398d521a445618491161130c6278847a985f13c423f46a38d4630bc51d869d157530be354869b148530ae04d809f0c6627d2351cafd15821a8c5244c298ec21d9458f85ed15c92e6e1dd82f890af2e6c17447f990ae1fe43a84c278376195a449c8ff1125306649686a50fba24343a84c1588e219525f7c1c10cad2fa62ea84770ac12f861ee878a97870c8c3ac4bad86461d6a5d5cbbd123d2e8e3858bd497370b3c4aa4b9987ba1e324a1c029004a1a444a0c2b7043d21ce4398974927b00044a4487398e625c2427c07d07de20ee3fa88f110e520de27d8c588ff31f6c48c47d7874e0bda3e8c07d0fa21fe23e5c38f06e91e6e228849888331c743c44303859e0ba207cc3510eb50006000898101c230ac4c4858112c203e44be856918a21244385897481d31f6c41d400181f20384000895d01d231544a88ba512aa0b3c1818305183220cc3e9884f17350c0e07080f901d231544a882cf17863132074c7b50f5631144b6898912fa25845d18569091e159c4ba84810bd21c2c3c4892d12661f743ea883111c603a44aa8c2f0cde315c348875b06be2532074c355175a1d6c0e98c56800303e407b80e11282000449d830312aa10643cd896d175626245cc83cf02aa0f7c074880f0f960c843f9807d09ea1f5c4a1893d03fa20da5d5cc390fad2e663ac8357129a1d5401480250d0a25f415b841f1862087a41ac91310691f5e3cd896d18ba24f40118c6512c215dc4b285670ad217f424c801d08a215742ac85d701b51e6e2be8c6512c11066181895501f203dc0708029004e000449d879b079e055460480e912a2203c3e587f3083226243d48c2712da26141cc82ed0ace214430387d512d224945dc4419879e30244a8894112760f7c1eb807d12b213d45d5831b03a60d5c4a684190fba24b45f087d70f1120de5f6808e8faf1c444be44198052009c0128831109a085420c82ec8f37) (ReplayFast.packedGroup 6 0x1db456c46038c061e8a6c3c5bb1b0b0e843bd429385260a441844d8387da36062f9878c9aff160450f4d7d81920e841734d7b82620b9a6bcc77115a11fae02c88c70fd535de55a857b159535d62d28ac89ae71aec3ad4bf997f215926b8cad30ee21d9c5688d6f8dca2b5a3e2c7c5001915ae240856a9adb0ae45adc05916b62122444c90b111135ae6318ace9ad30a1414183089acf068c32e4d65817a0b9a443c91d110d358e0ce81ce9ac30784321866a9abf11d432e483b8e1a1c3c03e883b07e1357638a8788969b14bc5a6807c9ab712342b44d5988d619526abc1c70fad355637a8ad29aa717a42b24d51891a15926a5cd4b15a5353e3718ad09a9b1aec3ab4d4b8dea2b5a66ec6e515a1237e66e88de8ebb1afc3ae4d498d7e1d6a69ecad31a7a2b5a6a3c5fd0ac9351624985649a87133422b4d418d7a195269fc4750ca934f637a8acc9a7707d418c48e39226238c3354d398ec62b4269bc2d707ca0dd269acb4b0f1634ce1eb8a6e9a6307ec190440f82d205b42b3440d881e02242064d2f8e9224843c54d2d8cde34ae471891312661e2a694ca4115e22bdc54782b707ae106a693c405170134965bb82e49a47177c2ee8068845317642ed8068844f08a411384b2885b10b421283189a4305b42084d1f8d121d445dd866c9a3b0bec17b813f01b9346e3b5877315393466574876d1519345e54a83891555344e1968d1185ae34361e883089a0f24143a64b738c7e2dca682c1dd185619a2630c04118c133ee01780330ab9339616882cf14d9336e31b863916091fbe48d87ee99a7114c2694ca1805e00cc2af4c5f85a20b92615cb71061122c648988b0928f1bd450648db9226236a02dc05b0eca1782408c91310212486686893480b7251c4ee8a0d0bc2167c02d892113b128063d58758925b0f745ce49218ede1dcc50089e11a0e0e3c62887091409016e2f0805b0b8a27d468c8a090fa6159c4a38cdb13a2157468389dd1a2e28345028c2b0f1624b4497887912420c8c1ad835d13ca27540bd82b7083d24863ad82fb19ca194c4fc405b8fa6346450485e1128e2774506809f0136016c02f859f0bce18cc3d487b5140a28444f283dd18561e2c3eac931124624843728c070fa930ae50287091a092e761678c59064a34424a3cd19141217843e9859f128e18442e28c2b13da159c3da8ca113a22794506805d00b62e744ec835105f21dcc1e44b9d8732032c19d8c59124a244c42882e705a2344a4a3ca0d1a3228242f087d300b6017c2cf85e70ace15940768b9d1a0e28343c289d113ea27940bd8c5f128e263e3dd8758928f27f402d8947131e020c1a8835713b2036c4ea8c590aba249422c879b122632e446d89f9197718dc3458cba98bf1e144f2808100fe251c4c78495004207ec3b989e10822301c1c483d7063224841918c5e973b0d545028b9d14221d6c0768cd3140a1bd44fc8cb90d7627f4502805b128e263c04186c50f36157406d8cfb0c7e3412669c6ad19a5224648988909a3317844e8857f0af227d42e289ec9a2f0f946894d158c7e1c5464b4d138ee62782688c9251a1f326c1854861910a2182686cb6f0cd1342e0e3865a9a13071c1174d078ed62842682c76f1401340e0d682e89a032efc3c44cd1992a1e32472c91511fe23945b48668995733442b34ca999ea21fa2f0cca90bc232aa3e1c7630f86280267fc0e10acd33ce3438c7119621e3266accb10f1133060f7867c995317844fc8c9d99ca28323eaccd513c117863e9809f0136016c02f859f0bc228342f185e50c661f5450887a90f5a1db45048a0513ca278464e8cc110bb301c3eecbf50ea11f562f0805b00be178c2f28a0d0fa6167c42e8a0919fe27f43ee87d513b232a43a8890f1246248467947d58b3e1f4c3ea47dd8d0a1a4c3ee47d599fe28243c2809f013618cc50685650ace1ee4040805d0106281439a87d5003e11543728a010ee2095c37047d593fa251c4c78083093211dc3ea855d0d7a035c66d89d5004227441a681c106960bdc59e838117ed33fe2b2849119fa27a2679cb7b19e6278267eca090b02274242ec09f013618cc3da856710ba279267dc9e90902020403f898f010627f424c870b0d1e007400f866901e2238c1a889130eb624cc35d878b040233e61e7831890bb281442e8cf113c133ce5028cf18dca335265ec6ad0cf9217607083d7180e249448f8913125e2174496878b0e0a1c2c4fe86ad0cfa1d6c0e98323062a0c3c4ee4cb98d721f5264ec6850d4a1f722f0c77d0bc132565df875091fb027c04c86850d1a32e425848d78172159a2f0c8fd141227c43e9809f0136016c02f863313ea178450288d70faa32f246bc68511ae27f435789e9013e026c319857b13e9235e04f809b0c6627d43b08a110e16027c04c85ed0f1224cc48988e30af627a423b84ad090219a431f88d691fb27c43e9809f013628143b18a0119e21a1435c86ad0d7627a44fe89d50c7e1c1c67989f50a5633e43ac8761140a1ae44f4852b0d76275435689fd0d0a28442f68789126624d448988ff11c623f464e874513ba0adc64a4cf98f4a1ec450889e50bda1e2415b8cf7926a1d1467ac8ff11f933ce3d7863299e31df43aa4c9d8d0a1aec64e866a99df1abc5974ced87ae1e2a675c74906111fce3f9807c99bf32cc18548cb919a232a66dc07f131e))) (q (ReplayFast.packedGroup 6 0x36f470fc3551559387623b86b90ca9386e3b18abe9c3338543858e178ec62c3a70ac7631609384e356867a9c2311dc5634e0f96861ba45ae4e0d9c0a324c58b4e0b8ec62bec6498afc9c132d0c3768b5c9c0f0fa41f38b5e9c0b1d8c5884b5b84362d6c10f4e03974a2a8a5adc28316b60af2700c75906aa286a6ffc3810f0537f60878b529bf71d8c58a4df987ca1d8c53e49f18d661d5243bc9f10032005400b887692170adc4854df785a222e26fac6e31631203e40787f29be722e44984df1903a05f26f6c63b1bd9307e1eb8c1f125d37be40b8b429bdb18f45a24899913213026f5cdeb068e0cf45194deb94720d0452a4de99bd20cd41a08a509bd328cc1958a34925f0e0c4974c2998522bca6f3c2d7061137962ae84510ad1378e57985a515c93786288851b0961377e1e8838908353776294852716bd376e06c83b905f137166e28a309bb3376451a834b142d376619b83351425375e520857b1475375657b85a515d1374e58186a1149d37460b081869b9f0a8415281a09b9b07e43414dcb8a36145c22b4dc9808600fc2b44dc78dca28aa6e2ca191b6e285a6e1c17b0c39320e31f8c829b832bbc2d28ae09b7334cc6dc4dbf87ae0f945374d338f1a36dc6994dbd9b6e29fc6498a7c9b772c543758b029b732a1c5cc8a6c9393272458786eb15f936de1f2878c9b6b28c457b8db38afa2b1a6d8ca9314f60b5c1f2837298ff2c0c5278b0d18fe2a126d7c51f0c1e02240b587350ce615a26d6c031005e0bea6d4cda91b5736ac2bd8581144536ae55c857f143936a65798a2d0afa2b0a6abc4730959341e23484ac96ff2dfc5774c718d3a1a9c57f49cd939a28d41978a12939b0d141968a1693931b9437a8afa938b1bd457f49c195d615fc51249bd9372178c2ac49b98aba05042ac49b181da0c6a4d6cb7b13531bd452f49a5808601043414913833a244a4d0c6a70ea1266e0d68b8c932f1a1c522499385f60be413d81cc930f1acc3ad492f85a20ce40d682e492470f44196841a923b133c22b491b82f60d14210491384e6072a485c2d707a20cb40ee830910b2106a484c68718e100864bf8020920f259c483490392be240a47fc98711fd23c64c188f091ab262c46a48d392f6234a468c96311a1233e4a988ce919b252c46648c792ee231a45ec94f117922ee4ad88ba90ef25ac43b42718062355a047c29504e100f6016803c809700b40254047812200d402340198032023a00bc017011d005600a808e804327040104907935a0082481c9a5004123fe4e4802091e3271401048d5939a0082469c9bd004123464d48020919f266c01048cd93260082463c9b9004122f64cb802091772684010487793620082043c0870041021604280208087010c01040418082008201fc03f0041016643b8058801b21dc006407d918e01f245bc8c7116d202646388088fff23c43ff47e991e21fa23e7c8f10f9d1f3647887cc8ffb242c3fe47f792161fda3e4c90b0f91209e4858826901f242c4074805921620123f0c90b0fc1192648e86489133247444c483f923a20fa412c91d1049200e48e88029043246c41047fb92361fea437c91b10dd20f648d883c9057246c415480b9236202a3a6c9130e9922e64918d068167248c05948ab924622ea432c92310c9229e49788a6910b24bc45c47f5910a1fd2435c88510d51fb646687ec9153233445e450b91fe142a0ccc8ff03311d36483874c914f240c3a6489f92121d32324c8d10c91208646786488fff235432447fd91a619222a3c8ab0a8d1fee45385468fef22a42a3450b913e142a0ccc821033102ce3fd80b28feb1ffc05947ed8ffa02ca03ec7f700f91fa63fa807c80b31fb402c47e78fce01623e7c7e900b100363e7800c8f9b1f3400647c98f9200325c2c329170920ee385883a968f00e45a34b27805e2c9a68fc6371a3d19c631f86709a4f010c6934bfd8d762ff261cc6a7187130fe3d98c3e9707010c5c140e7806e039a15ec09505790aee04a82ba857f025415f417d812605f20bfc09302fd034601380d08573025415c41b5805206d20d8c029036106ce01481b283cf00e40f341e5807207920f4c03903d1122e01d848a88cb00ac23244638056118a233c02b08cd14b604b852c808f0094023452f812e14ba067c027019d358e35c875a9aaf09cc6b14d1b86b61f5a138c09d04e130c61ac8d568f37010c3cd4c2f806630c229dc033185d126602184988a73027c29d4537813e14e2166c09f0a6d036e01780da81bb00bc06e42c7813a0b1a165c09d0595061604e82cc8093026c0c2403d807a0122025c03d0095061e04d81869703010c5c040f1807e03c20ffc04103fd11ee019847a81bf00bc06f42c9813a0b220e8c03103a1080e0208202840b010410242018082080223fc03308fd11f6019847c839f00c40e741cd806207320e5c0310395334e2748cd29a33346c68c427184e20b226d3c17b067610726d2c4970d052e56671878a920b248c4828b949b4719fc0e98da1861232cc3c54d9f8d6a1d6a6cecd8d15a9366e228867e91d723fc4754d9999ba2b4a6cbc5e90c5936561af875c9b2724345de8c929b230b94428c91310a1363e0e2865691d3248c47447f18d0a1d6a3f2cd870e3201f43f8891d0fca1bcc37880589b1b15fc50f4d8b88d6115a6bfcd7f15691fbe3f7807c9b13) (q (ReplayFast.packedGroup 6 0xf5c1a38cd0998f1b8c5324445998e13d42228dfb1b5e3a1c74181ad06820b443508751121e314c172890d177a1e341b68e8b15ce314c17480bd1156156c472859f0e8e1642745c1ad06821a8462982e9017a22ac2ad88e50b3e1d1c2c88e809d1306b431b88e49b5f36bc743cb011d0b1d8c57d4daf9d0636bc342869d0eaa2c5a741c5ed15ce3a063b18ae09b5f380c6d78b1d1c372c2c4f88ac51bf315f45174daf9c0a307c70a81ad05a21d544f887591c3636bc498878d1bf2396e2be8e009b5f0c8c62982e9017a156c2ae85dd08fa007c2288de50aca05ac6d7860f0d06023418a81fe9c07307c71b8e03163a38865588ba51505380e7028637183e06b4168875906462394498878d1bf20d547364dfb888a29343b18a46888b13d42228a430ff71b8c52446ef8afe284a222ccc709ea11146fa8b00888b11142f68add0d9b1b8c5714445888a1b34342875518e22c5a366c4450d9a1b8c3fd883312621e2438a86ef162e27c458346ef983e1e246fd87190f1a0f9c1f481ad0d961bbc7014e0b93f626dc5af4e039c0638843ac4e039386281c5618a2d00fa011442582bd043d1fee22286cd0ff637ee1918d93867e1d6451647fb835a18e416888e48ddb380c53a46cd95fe382c3aa875912721f6c22d8abb0d662bf457c8e3714f228941aa8e5b154d116e2be8a24888b0b442a4834108b617b456e896913de18e40d686a10ea2243c46c8c531172194417282e901521bb43778445071a1fec3f1445b88b61b3434286a10d2a39ac57c46cd86820b443a8890f121a2ef46498afd0c72151e0d688e488b7116c35086ab1575116e1a082d10a921d44487890d11b2314c5de878d0f120fa41f387190d9a2b744d789ef156e18e40d687e9114e194417480a908b6151a366c3410ea2243c62988ab0d9a15ec55d46cd86820b440d682e50d9a0e041b687830b3e164a663c4f516422c0c6638dfa9acf246c5184cc78dc62c6a472c8d918a6194466382e889eb13d46b385e911ca2bdc4d98af512da27cc5208adb15e629743b183410bea17dc5778da916923a0457648e59ace17a427a8d930bda28fc52d8ae715ca0d043b18ae11d062d2456f86950e2a18fc47287509d0715ec55b4d939ace17a427a8b1f1312272c5078a4f16422ba45358763068217ac2f78b151b262d245868e818d2a1d444878199122939fe3228e778a8622e20cccb6f05a218fc45c85450a8639cc33587170fe61f2412181a5033139ce0ed81d71689359e27a8d67163e2bdc5358e731ced39f61c182e69cef2c7c5278341161a1a543a8890f18a60b4473b8e7b88ee157405e8b3905d139de6c98b1e9ce72bdc7398e6b1ced39e635587509cef364c57b4e738d5e364e2bd8ac69acf13d46b38af514822bcc52e87630682364c5774d019a021d426c9cd931ce624cc48887511ceb1aac5978ab89ce7324c5784d938d0a1d446c98af09acf13d46b38a69149a2c741a08e7316161a543a8890d177a1e243858b189ce739cc73a893312221d443538b189ceb1e243828c631ce139ce3578e718af62b126b3cd6714ce38662bf8a149acf359c5978da89acf359c70c8933122232bc3428e711412381438a863f0cd212042b2856902d6183c6d4803d0a2211dc2564e718d0a1d442bf8e6f8682284a70cc65f1c3139b63b18aaa9cc731cc108841a9acf398c6b38e6b1b51359e1688b09148a38642bd834112662af442884770aba02f46b382e89cd72d245d08c630a3e05ac3074e6988b21952733ca4b1c5a2c5a732c2b70835398e7318e150d5e386c2bd8e049cc71a147318933122239943578da89ccb2c2452283410ea1398e7068c930af638643578ac09cc315643c1847917a5397e1c581a905c9397610f821d031607a227ac7550eb21ab427a8ae715ea29a45268b2116322c2c2f68e370e162a0c3c4835512722ac451787db1cb70e0c723c2b7123513d63aa86b90d5a1a143ac84f50bd215942408db51c8e17b45788aed0ec61c2c577863f0cd22dbc49a878b16960f5c53b83551549391e5718adf0e161d8c570863f0cd22dbc49a878b16960f5c53a8355154513d63aa86b90d5a1a143ac84f514d628cc52e8a6514c2295c70c870b0a5624cc49a8caf19ea1d1415b8a550ec60d545318d1514a113d63aa86ad0eb213d457b8e471c72386227ac7550d7213d472bcac71c9715f451844f585a21d6419187550d721ab43428e19126624c449c8851195e21943ed8ba70ec6392c72787151c4a18fc6418669007212042b2856902d6183c27a8e5707ae0e0c1738c5f06e60dd420d818b0502107404a80a90896051c5a24e598a8a150c0868b449caf1d647298e371c8615f472ace01142d394e51d857d1425394601c82d1174e075c10487c918be0e343f34e4f957e39362be8a289c971ab47158e498afa289a723c32306d229045768e3714ee0d545528e45870634a2721ca9f06aa29c2720c74d0b1e1644712864109b213dc08584c1078e1f8a71fc55b017a37fc1734e198f1238646498715160d38f63c68db707ae2a0c5d88ab09c7711646b34e398fb624e271bcdb707ca0c9c71ac1dd1c6138ce0d186569c6332cc6f34e2f8d721d52716c2b70672106a715c6ad0d722af2714c2e706ea369c20e8121014a051c08980d1100a2062713c3e50615389631f87151172388e49887889c43) (ReplayFast.packedGroup 6 0xdd41b981970db2091c02981a90226031c1754f2585a20e3c7918c251db724cc498885117e621947688dc516f60dd42de8edb102a1f8a791c2d1071e1fa43f7881b1e462dec2de85bf0fc62ebe6e28267175e2132791c2d1124a247c42888631db60dd2790c76f15dd3a96168838f0b6a2dec48f8863177a0dd41b9878b0f1a17a42f98ea50ade15cc7908a3b0aca1244522870b14913c864928587071e3c8419383391ca93c86146885105a2317c6e282e71db606942a5881b0e9a210c78fc6d9048d3c6e06682ea9d4b15c47524edb85a23b4417380c702253a4622283e507ae3a4476d8f1b14ed3c765b7889e9e372e945524edb87ae0f9478d8edb14693c6e75c833f1e330f5c1f28e549e231bd45154eb98b6a2dec492885107ae0f94168838f05ce032c72a4e919d723a445204eb99e223ae45794f17848e0de2788cf111e2b0d04789c33f14593c462da8b7b124a2144168838f05ce032c472c5711459111622288e50eca29a2787ca650e162982786ca630e1229923e3cf0b114e194416e87c69e1718f431d87c491cb1114472876515e93c2638a8aee91931f4446485f89df72bc43848aee91cb239477d8f078ae628ba782c53f0a821f1232cc4590cb13c0e3568b1916163c063858e3183ba38c43c54eff833e095a77ec85b12620c2c67f878c9df71d942224ed587063b5277ccab307a22a1277bcef503f615b43028ecc9deb07ec24b8ecc9de700d401c821a9de3024404a821e9ddf099c1bc4eed850e0a4410b4eeb8c2e1072407c30b0526203c0734ee99db2091a773c70b15512e3e0898b8f048d3b962b98a1a9dc73a743858aac9dc32bf43848afa9dbf2aac3848aac9dbb0d5450b4edb8ae6380276cc53f1daf19143a64ed58196369c769cc5b05cd3b46168838d1d9f033417348e5888a2394763c7651d8d3b3600c801500813b2e173812306e93b265a48b0a9d8f3afc58e4ec5902e20fc1238379014a044a761c83f16853b063b78b129d7f15fc5174e098e36382275ec17d0c391fe60d686a10ff2317a71ec8511c370b9c701c0bd0ab5239622285870eca2b5c5268b211c36380c2f485f30be21d542b3875901c238f44728b010d5a2c64585870b0f162d2c1eb8a8306aa2ac2472c6850eb2386c4c28a0b138e0b440d68ebd15620d545178a8307ca2d2c185885b18a62394174863b0c7a02fc3e28b430e262c6275ec3d7125e0e0c629887b1b4e28ba71ec2d1126638a464d8ab106aa389c5414e03949a380c5808ebd1c79386e19383391c3538f63c48e3d0d5a2c643858b0a9d7b24d467a8ebc9c5324e43ed893110ca24cc42882d107ae0e0c7144ebd8eaa1d6434286b90d5a2c645628b0b0a5638dc3858a830e8a0d5415b8ab09c370cfc7008a829c0729347018ad68b87016446185c29c071d3c3aa8df50d0a380c70d4ea98afa2b1226cc28d1845111622284d914ba29642b98a1489b3111426c8ea91d772bcc5658eb98af2288a75bc6410c862d1275ac5f70bea39fc32387c516860f9c756c71b0f153aa622284d915962b6c29e8ead1d522baa759c6ad0ca93ac63848b4a9d5f21ac49c4ead94820b44756884d114e18dc5768a230aee27c455c4ead835a2f0c16882e91d57032c5114ea9944615dc3aa86b915713a5e3568e9595da1c2c57844d9888a13642db4e5f88b22ce22dbcad90ae628c226cc4451d1e363426c45b38b6e16cc5ae4e21868237161688e5e9b1b15c46c6454f8e8e153c32844d99b8a2b5c5738b1d0bda13643c68db707ae388226cc5ed0b4214f44c289c705a224cc498893712721d3445588cb0fb615cc2c785910216043c08684d90eb23a8419183d70706106c15b8b189b8b3a5474b8dc488cb1c2c5a54447888e11926e2cdc51d4f2b54752c573145937163c683d706d23a942b98e011b893a963c683d71b6e2a845d28a729d2b24c4455893305a23a5456a8ae50a7a16842f6874d1d47163c3688e0489b3113c60f86390c7a1f14006881d113a05f430e84d909ee130274ace951d2f17b474b4e959d2a3a5e74b8ac89d3714fc2a087c09d2f15cc5104e959d2a3a5c74d8d390ae63a863aa8e01144a285c3568e37144d3a7e74e8e3714dd3a6e49c87db126222ac432893310a20b441eb83830672369c1ba8c5f05ce10741b9841b174e042c08781a50352024c1568247108a210440487eb01a2168c29e858f0e9a113c3e4876313753a5e74b82d10eaa1d6474d853d1c4a15cc51286ad144d3a7655386ad15513a6e5668aa10d5a0d545678e3714e53a5e49c87db126632bc42883d707060ce46d3841b18be084415b820919061d5451286ad160d3a5674a8bc3035a0b4474b86371266214416882e91d36032c51389f10ade287274dcacf13e23a6650f857d15693a5e49888b90a7a34e274ac93105a218e445c853d1d252d6e428883518be0e341c58b5a9d271b8c5694e918ae2292a747ca3d0ae6284a663c0cb142513d61eb83830f1a24e43ed8da71425111627a844515ea29045758a5d035a0b446638af306821a843a8890f0ec62bbc31c88e4998f1d643aa8cc71d1b1d8c5774cc78d0a0c8c1688a41035a2bdc31c88e510b621ec4988cc7154a0d5453b8db707ca39161858cff8bd233fa663c3691c89111627a844514be29a4663876314c53a2e3a88e8786962852741ce7f117237ee2a287c89b5f)))) (q (q (ReplayFast.packedGroup 6 0x293c4618b1f071e2dec324885311ba2b64518859f1b66156422c8f3513e22c0c65d8b0c984718dc34586508c93167c3244b3182a23caa461cad905a20e3c3fc8b031186249442882e7017a15ec708855c91870e3c3fc8b0315b22dec2cf857b1e6a2b1a324c2d11c3502a605280a906f222e41458660804b3a442c38445004a29043248f29118327cc4b689b305a20e3c45f8925123e21444318bbd05ce0dd43c5878d184a048c0528f2d02a6308a45fc2d1071e2dec2728baf0b82049c09883750fff0b9c42888668c933ca41eb8aa507ca29dc1f484d9174a2bca2e0c5c10f9e230226ccacb05a20e3c3fc8aeb09b22494428891105ce1d4405e86ab1662157226ccacb071e1fe457589f312da0b445bd859f1c7a219c26c813105ce2f5c48c87510d563cd455c44d989ca0b441c785c1117e230c460881500b2371413386f3109a2f5c1bc891902261d44003800901621a543ff88a6804b3a442c38445004a192426c83231e9b3d347a8c34314253d363ac8a4a89b325344e982d1071e3b2c26c878d126624c44288bf310ca317c1738b7b06ea0dcc131818d014a16e43f387eb0f9e209c422881b0366044c3758d9380ee091a26ccecb132a274c168838f0be617c47a38925123e21444318bbd05ce0dd41b9878b014a1362324c64906460d046c947f7802e23c2324c6490b0e0b441c78ecb1e763d14492891f10a2218c5de8ba718be3714173899b06ea0dcc3c5878d034a029414685f30226206440d88051086034412387150db21d343fb80051e9227dc44a89fa9e8b0b441c78b7b0b3e3d1c3c68e3d12652f9e49e8ba717ce2552765c2d1071e3b2a79dc58705a20e3c79d8925123e21444318bbd174e317c6e282e706ea0dcc3c5878d034a029414685f30226206440d88051086034412386d90e9a1fdc0028f490afe281a79dc2d1071e2dec2cf85b9175e3cec7a3878d126624c44288865174e0b9c4cd83750f9e02f4052880701a215fc7a24f478c262dea324cd9d1e8e0c9c19c833f0c913d1e168838f1e9a29cc7a38ecb9b0e249448f885110c63b2a7a3c9eb12ca161c168838f1e8e1e34499893110a2326c5f9886506162dec1ba814f0b723caa7a3c9ab13d625942c382d11e8e3d3e5f98efc9e9b26ac4f589650b0e0b447a6878d143e3d2c7a44f4d9c522e945504f4b9b0e2cfc6be4f498be217cc168838f1e8e249448f885110c62ef4173837506e61e2c05f84d89e8f17c42f982d1071e2dec2dc8baf16ba1fac5a188ed1e8e1e2c499893110a2219479583749e8f0b441c7871b051a1c4c1b9870310ce21444cd4baf85a22eba012c3e507ae009451a8a390dde3c665d28a4a804b3a44222802506461d6478c4f39817a0baa78cc4451d223c540124e1f9c060baa42ac1a905d500961eb83e50a4600944f18ba513b5009629183d707ce0f941f4858705a20e3c0128851174e317c6e282e71336069405e8f191afa15f407d8f490ab6167c5bd891f1252218c46587e51e8218743fecddd1c3d1f964d1899d134e3d1c4da46499c0229ca30dc38f10a2317c0d2899b05a20b9c6e28ba707ce0fa45bd8d870b723cac3e787e70fc6201c41e87ef01a20024054874d0cc20de443589390f1210643f287fc804b161c433892512663ce45bd8853109a21542cf86130c3630144098f4b004a192401b80351356380c0814025804e009400081028c931e241eb83e50b0e19243888e1f94fe387c3ac4f4b92920f941eb89910f12161c32487111c0229fa7a0c3e707d20b441c785f11e813d265398aa1159a2ad47a3c3551ac5198636982468c930f9c1f487e91686206c5bd85b9071e361c1f383e905a22d743f281a904ce1c041358379022602c40038009114e19243308665042d3ce64928b7b0b3e0e3c1688ba705ce3ce479bc0bd0ab626aa291c523140e2d362bf89ce8a470e3c1688f37124a214417380bd133624a4465891f177a24441f383e90b0e3d143a8857f0a461a5435380550b7604a44c8857b1e8e187441b8b4c9e8f15fc2f48dab1692289a7a2cad51e872bfc79fc55d1be311dc6d445238afe26441c7892510a2317c0d282d105ce37145d389291196247c5de886307ce0fa429185b90c263cac5ae87e30f120de45a1883d0e32091a291c57f07ae0f9c1f4852316ba20745a1817d0be220dc30e45238afe0f5c1f383e905a20e3c79f87891e86148c38c861d1d8a37c27a1c7e91686201c76280d1015202943a686d906f13cfe1f383e905a20e3c2f88f3f16853d065a18b5d1e7f1bc47624f3d8ab62b5279dc38f140e27ac3fc89f70af63cd44f34f379e6e2dec2cf857f1b522b5479a89c5162d3ce6499886716f616e46c383e707d20b441c78c5f1b8a3cac0d28b5d0fd60de45a188450be2091c3f287889e6f2dec2cf838f145a287c3fc8a251b563cd623b85589e67317c6e28f31834a2d4a797c4710ab13cae1688dc505ce1f3c052881b02253a462228e9115ee293c752cea51db70cfc5184ea58b6a2dec492885105a20e3c17380cb14613a462228e911d4a290476d8f2905a20e3c795878d126624c44288bf305ce15445bd4f2b85a20e3c0a9837510ce3aae4288eab05cd3b6e52085871e563ca44f9896d05a20e3c7968edb0f153cb63898af09e5729044f9896d1366161c7928f29867e288a793c2d1124a247c428874d10c6) (q (ReplayFast.packedGroup 6 0x2c5c7138b090d2236a45da859f16660ba405f80fd01f6086c10f861d1c8214a42a18e509667068c0d68b3315fd389e5258933067e282401e8c9b05a236a45d08f9301c2389c5404d03817a340a7c9cba109222d240b580ed0c1e144428f8d07191e23c27c8c3d71f1b0e0c6d34dab9c1a24cc4888ec70afe36aa7abce0d126624442bf83410ea215ec35386a10d0a3d5a731c3831cc53d5e512865508ee2b026d5ca1306821d446d586850d2a39ac5134bb58ab23cd422c8bb515fd38a619c8e288b8713942e14e0d9c1a2bd45208f8d0bd21d9456d85f70bea2bcc1a089f312da26cc7ab8aed0d2a1d44487891503323a327c7cf7f0ab53e365788c931d193dbe08585909eaf2d246d44e0d9ede3d5c7068b1c9f170b4462988ab05d60344004810f0982165a7abcf571d7d3e0e0b380ba9c131c647044f578dde11147b7878d0f120d042bf8f890d4e1c443a8890f122e314c4658ba91c421d944c88f57071a273c1eb83e707d23dc43f4881f1f0628827abc34105a21fe417380bd1ead3af66ee8ebc9f1315fc5154f8782fa1fa440f4f8583fa1a0a7c1cddd16ba05f42d1861c9f0307dc18c4f7f826a02dc06d4f7d965e2a9a7b7cf6f1ef730a458e4f7985a20e0c6d383751eef219443d4f7598a63bf2777c2d10716371442688631ddd3dbe2bf8a2f0bda3dba7b9c765147d3dbe3b28a209af70b446bd4445888a3aea7b6c6af18c53d7e2f68ac90ae22b926bdc38d1af53d762728b5c9dab2d0c70cc83f048d35d62b88a72888b11142b9857f15a931e6168838d18f123961688ed48ef324545b7866e888b239450f4025888a00945358a3314ba1de452d85a51c3235d4499893119363d726baca5d14b617b47b64779804a111453589d712a2297451985871ebe35d449989311272326c4328f5d0b7216ec7b78a5105ae0f9479687e3102a2854199877906153cb61c8826706e51de6796877906e93dbe3ed8a151ede1d627b8c3e907ce2d0a7b7c32306aa3d9452a4f5d97e63d727b1c35514a13d766038a550eaa1d64191835514a20f946f381dd14c21ab47b14d75804a11145358f5f14ba35d43098db70f1a1e2452883d714aa3d747b4ca5f0dea29926baca5d142a35d4492892b19361f6c7b48f6d9b6e1e3452883d7174a29527b5c70116b93da62f485670eb203841918f6514aa0d545288f6785ae389a7b2c3d71e9935d66038a551aea36dc3c48a511eba3d8e4d68a649aeb301c52a8d7516962e945284f5f804a38665338ded9c3229725a8c3e51df9140e34a81dd16a21d421b8c925123e22142c8858f021e0dc42818ded0e9935d63bd8391072635d27aecbb10d5a3c3a7a6c3891e8705ec20e4f1993b2005400c8017119d35d652e85f10be6275c4cc89511e322d0c5ae86f11ae93c6638d8d758ede298a324cde714a1009622280250c9235d2752c4b70b1d35d65278edb149e35d46ea8b7b124a214457b899b1606230c58f8a310afa38bc5634d759d4a2bda324c649064635d47a64eab97e62dea6bac64906461d6478a86488ddb16d46ba4649804a11143248a41147e3ae41f283d7146a28e478c86ef1481192601282d1088a0e3c3248adb1d561bb44268bd710c62ef449583750f1a16245bd46ed9d563a443768acb05a20e3c173899b017a2bac708891f177a1e2c74b87548ddb2b6c168838f0dd93a4656d82d1071e2bcc7ae8f4316f63a4442688631ebd3d0e492891f12222ef43a8878b0d0a1a543558f429ec3243c48688651ebf2ef41ba85890f193d765798acb0b562dec492891f12222ef43a8878b0aea1a1434a8f438e0a2ae46318aec9d570f941eb8a77154a2e9473acadb071e2bcc3fc8aeb1d563d0c5eb89190ea21a1473a4f43871e2bcc3fc8aeb15b63aac62f81a31e86249448887510d0a1aac5e28ab89e870e3c62f81a503460b441738dc515e61fe45758adb07ce0fa44f9896d13662dec27285b116ba1fac5a1884511da17d47a180a91e6639fc38186a70e2234027a1c90f1ea61d42054c86501513aae168838f15961bb62d58b7b1d562492324c025088a1bb475c89ef135e25a4765864914423d243c6893117e63d123fec7510af61a1434a8ab71cd62b7a376c3e507ae3d0c3fe8bd712562dec2d286ec8ffb3d0c1eb83e707ca0fa4168838f174e3714173899b1eba16942f68b7b1252232c7af8f4b0afa03ec3f2861d012e1ff27afc99b1d413d761eb83e50dd93d0e32482d1071e3d542d28b7b124a2144173899b017a3d647a14f5b88ee15727acc57f1eaf3cfc5124f5595ca15fc5104f538d0a195a324c2d1071e192475c8969135e27bc56485b516f6247c4318bbd06e61e2c3c68c25051a17cc7914eb98b4a17b45bd8bab0f1919261f283d70c923ae45648a73154216942f68b7b124a247c4288bbd13361e245668bb10d5a35ae567870b15a50036260889d00b2263400646498c922b2456a85a50bda2dec492891f12222ef43a887890af61a1434a87051ad62ad2324c3e707d20b441c785b516f615c4492891f15ca26044e18a0710a222145de85ed0a7a317c17387890b1e1d340d280c70a06113c5a24025804a293c76d86489e5b053c05581129d230e3c1688e3d85ce02f4708cb7b11bb167c2ad46499d2200945278af705a211141c78649124a2144173899b160628c405e8ad90aba11dc6d9464995b2) (ReplayFast.packedGroup 6 0x140128467082e15241c7874f0c32249448f892910a2218c465898d1c52160e3f48f71116a20fc2c181211f0d38a604b80930c3926362d28a208c332dec6c385b90b4a1bf44b489ef1c0d148e01284d9047e00145158467871e0b4419f84670dea186471e833f0dea0b447a5878d0f121c2c29148b38b4a2dea30cc417071e0b443a983551c7a36dc53a8a790b4a2dec4928851171a15f40d18bc51c85119e168833f1e962b8c2d28eb916f60f9448f8a7f177a0d547148788800b13642a4823f1ca222cc4998931126a21444488bf310ca33d45bd8d870b3e16e451586fd0dea3aec30c803b127626340028035136a1f9c79a8889134e119c29586a9094118661c786fd0dca2dec2dc859f1b0e0b447538f4506e6156c05e82eb0426083c2cf855b017a0bac0d280291dca18643a24ee58e26091c42287eb1d971dbc4ff4ea7871e1bf45bd859f1b0e0b441f483e71292156c6ee80bd05ce0bac109820f0e8a1c443858ea69bbb025c6ee4ebb86463b741f28f44916726446db8edd0f1a0f9c1f48789082e1d3c5158c930e221c2c7538925123e24a442888631196273c1f383e90a920e3c7b887ef107e22cc75d85bb0b06048602982d1025204841758ec786f206941234ebb8fde22cc2a48f871d76160e30e852b0b053aee2cf85b90ab6252405e838b16b93a9e3ad8b7b1b0e16e437e86f51292382c3568a249d471bd455d4e918dea2be2728c23f071e0b4419f8e511c7b24cc498885117e638f2737c0bd11b9394626c823f1ca21dbc6de4e518f123944385833f0dea1e341688f4b06aa148e2918e6e9ceb1ab43ad4e6f8afa1d6c7158aba9ca31e246db878d05a20cfc7a58a7f06aa38a62918de38afa2b02291c9871ac623944df852291cb1bd43858af88a4725f45018b0715fa10647b886ff1ed513d619d88e4847f08fc52684f50bda3dca27ac23f004a136452687b109ea28e211fc4d9004a148c11f8f0715ad24de3598c62847f0b443d88765047e24dc1eb838306720adc20d887d10f621e44288865177a0b9c62f8dc506ea1e343c58c25024606940a985ed0e261c244d789ef1d8a2d0a49bcee5154108fe1688ad315c626fc4be8a03155a38a42f6853d0b420f5c1c1893110ca22ac1b9823f1c2d170e0e98b908b672d0c3f485b3103e3af2294c1a3197d148e16885490a52170c4e3898515ce17b42918ab107ae0e0c19c878d126624c449c885110ca1f6c62f82e71b8a0dcc1ba8f9108360694085810f055a3942291c5290b862b9c26c8025145e17b46f1893312623aa464d833f05a2148c1f2830b1c6e03845d08b0a8a47148c49b4de3963217b46db87890a46378a720c33f18f237145ae45c38a92136401287b10b8639044998931127221443ed8e6f1cea3a261eb8e2d870638b273ac7b1143539be43282d115c626fc4be8aad07ae0e0c19c841d08360b9c62f837506e637140bc82ad014a0694728c0d1100220f43e08e7f048d39062e18e4107ae1e342f68a209c83009426c87b10b86286a714cae319162ab26d5c3d70f19170e01284d90f6236ac49c87db1f22170c49c87db1f2224c419f82d11c521a1435986b91c822aa2714c9390fb63e44498833f05a238a47358aa9165e39067448aa69c532ab434e8f7c9c1b143c29b4dab867e1ec46d582d10f1a1e2c61285ed0be626bc4f78aa315c60e0c7c88f790e2621f43f48851103631e417380bf022536ae3d883d715462ab42f68855992639b2294c4d90a92161c294876510aa24cc4988e2919362ac451782d1067e36ac541830b061203840ee8b0b17423aa26d5c355126f1fc419f8ea9130e358c5858e8916012156517878d0bd21e2c58c870b16162d2475445c38afa2a7a294c529067e1d94517438b85a20e2c42a4529804a13642948937119624d467a893310a20f5c1f287651562148c58c87f10b8617a46d58a2e8b87161c51783d71562282c4e38dc505a22e9c1f383e9079e152463c8ddd1bc61d1415585c30c3a05bc07d843507020b9a6f1c70b1616261c754452987ae14a450d87b1145d14a61eb83e50a5217a43c38dab156234d42e785670aca03b46ce4dab8f62148c54185670aca1d6c0768d9d0ba2036c2ae84a51d5136762ad85591efe036c228859d00ca1dbc377c51509a514a62948765156114a63d88b1919263b02291c3550f622a0a26cc4d9149614a47898af31d4e2bcc525838f05a2148c6f18b7b124a2144173899b15fe02f479f44d98a521bbc52083411b3a136475d4d9d9cea3a4226cc5490682161c46083e909b11bbe37787fd868639ba377c5290ae21bbc499885112222e343a881a30c9e1a143fe8a3d1bae2f1452147fd8ae2367429486ef12622fcc5bd85a51266244429187fc8ddf1bbc2b88dab1b392fd65fa8b7a9b5714a46d585ed1eaa148e2a485231d9615242918f3a9b5715241c787f905a21e342918f550b4a2dec492885105ce02f47ac45299c1a24cc488852914822bcc1a087511b1b1a9c57845298a5238346c68ad5163a24c445582d11b563d7c572853d0b423a8c45c4dab8a5236343b28b1c8a5314a47bd8ebf0a5217b47ab8f728a5338347638dab0a51389e41e82468a5314a451645a78b4e3dba5dacb5d0fc62d0c3e087110976142a599c6e3162114a65728a071302292c49b88cb126222ac4998851106a236c168833f1b8a))) (q (q (ReplayFast.packedGroup 6 0x2bc457a8a41088e120c5bd892510a222442918a228a5f19047394523871e27cc4b689b305a20cfc6be86f505ce371457580bd1ac62ae435480450fca141427d8b610941120e51189f312da26cc19f84830bea16242d885af1ee23bbc5ae44838b3e17a46ce8ada888f13642a48025000a0dc43dd83e514ee0d545788af5148227cc4b689b3088e24cc498893510a22fcc5bd86fb0dfa1bd45758d631572288c1f383e9071e0b4419f8e411afa2e341738f710b821f9c0d280bf0a4a1f242418bb489fb1bd457544478f121bd45758e970eb50dc652089f313660b441b487b1154a2bc41eb8383067234a443e887b10f221444328bbd1b8a317c1ba83730f1a08fe612878b034a054c146805396861c2470c4005800a3a3c002823f06e2292475c8a3f088e1e2c3848052888f25344e9838f05a224cc498885117e621945bd8d8706ea0dcc796859f0b721b9437a87e70f9e1fac413881b108a111c0898007014a06cc175444780ee091c2ad818d1e710dc6002837114250e2e37a8a4286e3001426c83d7147229241f28a3506aa0f9c1f48995129e27544e9823f06e217a42f685f10f0e28fc3f788470aca159c3ad852301da1a142cf85cd0ba22dec03480db124e097c2ae8cf5057212943a2852b14750dc652483d714720f9451a835506e22dec48f8bbd0f1215f43858a3b130e29121b8ca490b4a015e51f86e500a71dbc5234005847e136400280531d720e3c02b83710be617c41c585b516f6247c5de878b1322273c168891f10c60dcc1468375124a2144421807d0fd22d0c422881b1e4e15047828113034a3c6a1c5c057143d0dc63c6893117e62dec2da86ed15a61b943b78ad08243195c32d86b908f5015e75c838f05a204843c680570b6a015411ecb3f16f5015e19f805705a23d2c75c896513563d22090c33f00ae0b447a5838f126624c44288bf310ca210c02a8b8d1b8a2dec1ba837315a606942dc86e50fd63cac4228d9280a70e3c16883d700a62a842da8b7b124a214450d8055867e315a029c3e500a6015476e8121143e273c4c88a2b05a20e3c5bd892510a2247c431892719ea1e1c11e83710dfa0b445bd891f10c60e3c1f480cd0be23dc440b85ed018e044c1bc892510a2210c7a081970a961d321b8c2eb0426083c0d686150ade1d14783423d85a20e3c42185ed171a0b9c6e28ed1116901561c782d1067e015c02a89ab0b6a032c5bd820d967e0b9a02bc57313d50156168833f1e9617b41c7805516f6249448f885110c6210c5c682e71b8a22d202ac2d1067e3d2c2f885b90b6a259471e8ad280a70f941c78ec71dba083448f8929177a232c3c48e2900a6169479f891f177a1e24168892510a2210c49488cb110a218c1eb83e707d21d3c02a853d0ade169c1b8874d0b1e16cc79d844f0dae015c44c8f7080ab1e2442883d707ce0fa45698c930e22160a029c20d123e2ef43c48f3f041a24a44658e29123e2ef43c48863124a214441a83d707ce0f941f4838f05a20154029805703520e2c0908a1f018e15bc0be8f710fa21fcc7c38817114a1f84417861d0226011c29783790e160acc39e823d03d208620bec711145504862da8a1e80ab083449488cb1c52247c5de878905a20e3c49288511086218c30d812102fa015406682eb034a06b42b784471e763dc2223c8b1110e3c143a684470aa905f63c482d1071e214442183d707ce0fa42b785b3035a0bac063854b0e9a3c2c40e8f7102fa13f430e45b39e7616cc78341218f120b4442183d707ce0fa45698c930e223dc43f4883f103e3af409087390c39186e2dd861a9e7f26ac4df870b0ade26dc4c389a69c5327ac2da8e289e771c44783cafd1ac62b0230dc5b90b6a381c3888ad2841b0f9c1f48b7b1b0e16e42da85a512ca27ac4d58ad30dfa1bd46ee8e07159a1c443c48933126a32bc30d8cf50fe21d6c6b187450d5a2ad41068acf090e19ba763c3e5071e0b4419f8ec7124a247c4288bbd13360b9c3c480cb14e62b4c56683550e1639d45674ec785a20cfc7a583e7071e2dec2dc85b50b4a25944f589ab15a61b9437e8e070fd61c444228789126624c4428886516632e345988ec6800b08fc3bb8025000a1eea490c3d71435186638e848712421062233c76f1555001626c823f000a17b42338ae3144217b44f789af12d217c4168833f1e963d2430c8f71124a2144728c6fb1c81119e2338e509d77001c052838b048d394651586e51ca13a9e3b78a7c9ca31dbc514498d8dea2892421c02700520baa3f2c6fb1c0d119e2f985ed071e0b4419f8f4b08ce1f947a38925123e214443182e7171a37141ba8373017e0694089881b10862ef43c587130e12091a3f2c33f0dea0b447a58417071e0f944c6861316f62494493891f10a233d44318ba705ce2e346e281a51ca215f43f24e518f0e0f9c2f985ed1bba3d0404a87f10e8938f637e8e069b3b148c2b2498d87ca0b4419f8f4b0bda17a41c7835519f626744aa89db13ba1594291859f0b9a17445bd8069124a247c12f885110c60b9c5c688b5834a3d02291c5670ab602d46ce446785a20cfc7a585ed0bd226fc4be8a031e9215942b383e514fe0d54076875b1b3a174406d855d094a378a002c23f09b2009400284670a4624c45f9898d16f5148e01284d9047e001423389910a461e24388878d07ce0fa464984d9047e) (ReplayFast.packedGroup 6 0x21f443d8879106a21444328bbd043e08746e2837506e630943c581a50522054c0294dd5934224643ed8ebd1cc6375275ec3d71ba936be6c982d1162e26fc4be8a03155a2b041eb83830d561d44487890d18a621945de8dc518e60b9c1ba8373184a1e2c0d28153014a048c146807d0fd22d0c3e288451036091c73f811290ab364c6d78e8f155e26844868bbd10a93a3e1eb8e631cf738e43c64dd58b022a7a6d7cb17155a2b043558dae9b3b1ecc5f4cac5163a2ed62c08a2e8e7b009439e8bb50f722fa46c9c34106722aba5f4cbe91b2624846ea87091b3a24643ed8e679cc6286a6eac78b126624e448887db13422cc26cec9a11c09364e5f482d1067e364c6ce8dd50ea2270c5038aaf1caf2cc41c1823f90fa21ec43c885110ca2ef46e28c5f06ea08fc1b94dd5867e0b44487890d1232314c5de87db174e30943c587090e2637542fb8e571cc6278c4d18aa716861bdc7204e638706399272bc2d11c9634e402a83831cd9392e2ea8f349c7b2a844978acc9c532a8c4978adc9bab1d947404d9d867e0b4434286a718e22abc598838310fa214462f805503462f1456a4d93867e17a41eb8aaf0d4e1d4448a8b6f1b2615e45504d938baa2d242b28aa91e6a12044848aa697d317a45158b1706822ab41c187f915fa0b446c98751121e314c1738055017a2fa45694d93962e359e34a8d2996922c1a5dac7b3163a2c6444e890f122a24345de8b610f161c2c4618b0a96c328bc3c38c531c422dbc67a86a70682261450589c705a231e44618b0b16c2381c37b8b011cf615e456b4b618bea20dc2828ae70e8a24243378b0104122cfc17480cb15ad2cfe2e28f34918717a45a4473d8e7a1e34499893910a224443ed889d0f662cc41a0875106821a9c4614b31955e0e0c73348c3962e398c556473d87ae1cf44998911113a1ecc5578deb13422ab244ecb1d16320d044d0473d87ae1cf4558885515591f3637b8e068e7b1e2438287b3138e282c58e8b1906821a9c38587110ea22c2c7b8890f0b8728bc62989851416390437b8f6d1601030e1a28f64804b1f3439e8777018629ac52e8a33004a1eec53285c30bd22274460c64914ad226638982af113116ee2dd88b587261dea44ec5650ace1204248848f091a2984348870b113a1e2c4998caf121219bc52f81dd1ec6358a44ec3cf07ca29441aa80ef01da3c647c088ce8b87030c5358a3314ba1cf43e680250eee1eec53285c30c9315f450a45c394ae23043c68933193622d452885c314c2077437a86491139170e4c385c30c930c8c1aa864891830f9452888b586aa1bd444ecd6314bd22461f383e90fa2381c47a86f30e411cf60618a6b14ba009453487cd0f62299439e8890913333dc3c5489194aa29741eb878d12721f6c51982b711022852443c6f716b922061a2817b083d205e32181d70cd51ffe2ac87e588a613a423e47cd8186285406186d714cd1cf62f6876514b51b5e2bf8a5c889f0f5c7a140c3800a113c06146178dea2c0a227ca4f1db6293c2278b0313362f5c4958b7b1b761dbc6ea444f95ee113c5eb892b16f6167c2da8ad91e6a395a293cb1b0dca1dbc58a444f949e0e3c1688527149e113c58f8b8d034615146da45a79c962bda2a2c6b91789113e57b83410ae2230a061c005149e2bdc0128b210dae1ec45598b1b07060adc2278af70186293c3d88ab316360adc19c83830a8a314c43d86170841151652787b115660ce41c182d105ce02f42a285278a4e2b622a2c55d08ee36d2061ca4f0f622acc58d82b70706030c227cb03089e24ba061ca4f0f622acc58d82b70706113c0618ad9149e1ec4559838305a2149e02a8a308187293c3d88ab316360adc1c180c3089f314c43d8d668187293c3d88ab316360adc19c8383141e272c4c482d105ce317c05e81a5088e2ba42ad859f0e7a21ec43c888110ca22ac465844f02f2042c06185a70c3a0dd42a1852707a60f545a2444f86720e0c62f81a505a20b9c50789cb13121514227473d9ace293a227c3390706113a2a2c0bd0a92272c4c485450a8615743e68477100e2b1c2be80d0889f0b44442858f114e1644227810f09be3cca36bc00515ee2c7c36b857115b11b5e0028b1f16362c8439e86d716051cf60028a4f06822c6c3538751121e314c57b82d10af639ec56346d78ec61b8c58a46618146039a2a0c1ad1c060ba226cc2850439111e2e7855a86e323a445585970e8e1b7207dc8510fb60b9c20e80fb14450016002802509b20dc457a8a4113e625b44d987bb15e2111c2a08acb0cc21e34612878b0e26288c1c782d1067e01544268bd710c624ac1ba8b7b02a616ac7914661959624c45f98b7b0b561b947908ada8c37065c33045419e5215042a4838f05a21bd44608aeb0b662dec48f8bf3177a3bf43c58a771d2e16e61aa875a8b670b442cf85890ab60dd405e87fe8b07214417345418a920e3c4f9896d13660b443c68933126221445f9886516f63cb41ba83730df61b9437a81270b821f9c3f5805915d61f8c087858b100a211444e874d032e091c3e0807b0c822bb4356865703462e3419f8f8a888f009426c800506e21eec5788af507ca29dc1aa84471596288c37a8aeb1ac615dc55c45238fd621141c782d11661120e4268bd7177a24ac3c48b7b0e2216f42df8e3c888f009426c800506e21eec1f28a7706aa)) (q (ReplayFast.packedGroup 6 0x30e471b86911c4a18fc6418817133a29c44aa89db14ea186474181db0dce06643f38e5907d20e341ba4c3985a227ec4ba89b715be29ec3738e7f07ca0c9c1858de71d42038c0ea8c7916a52fa63da889496b736f42a786ad17611b6e3da89f10a822e9436d87630dc624865828e3714f91b6e57c8e3714f1153e3c48c930e162c122a0c7b51c5d117e3da8417163225f4501854115821d8c5878bf10d0a28ac3ac833f008a0d546de8a7f126638dc46d8b070d5a2bf40d6863916b6117c32845418f6a27c45838e37174a29fa148c2910a82292c51d8581142515061488a4d004a292452582d10db617a43b28a3f0a82153a39ec8a10a5915067258763147a291c29e856509021244522868d0a811b6e52482d1004a1b6c51e873d0a9d1f7e30085fd1d991cf63b18765148e28fc29e8e25148a3db424886af0cfe0a946a387328db7392c2a7c76309bb290c1b8c6e3148d0a461b8854f1b2613746c982d1052108fe11f8e628a9f0dc439e87df17d2009436d85e90a9e260c5048ac3124230e456a48879b8a3b444434cbb96861b9c72049218baa359c61f862b0b86156406d84ed003a11f22a7c5e9068226844868bbd1976153c3848b4b0dc629e44908abb0aea2b32490cc3f0b86159c07680da8a9f0d0435389a1122a301465d8b61121e314c490854f0aea0d044d0890f18a6248469c47c7806a00e44da81ad0435153e1688c53174e23644d38abb156a06b437b82e90a9e1f1c45c492186820b442ea892099770d044d0890d177a245467a86a71c0a1c243c583e91976398470a86e71cae1d947104e61812e02543a24e578bea0d044d0890d177a37544878c5305a22e9c2ba89ab1686390450f4e218aea2b2270acab50af2287265dc549113a17a465d8d669c0b17a470287631c132afc2ba8ad09c0b1754702809b013e18c2702c76312f6359a6eac3e71b3b1c4c3c54b619de206b44fb46db804a2d8436d8aff0dc62d847024c398aee28b236dc76316221ba43b18b1119261b9c3b28ae505a224c473f88ab10ca24cc50389c3130236746ea8ad50a7a1d343238c3916621f8c70386db0f82043c1bd4dd59412260c6b34daf827218d26ceca0913061d9457287631622281c4e18981097a359c56a853d1662191c3a64d678baa3982619cc3306f530e6168838d02160de4619c6db0b2d2d863b18341134224345de8c93157e160451447d38fa632ea44ec02f0066259c2ea85608fa7026c04f87d30c691f1e31d863d0f8d1f7e58b852f9582160451544dd96322ac444e83d71866398a1b8c2d1004a0dc42f484dd0a5e2c746ea8e4b0ec61d9456a8b1115ca159429e84811872124458485418c7e227c5b78c888a5f17a401283411342243c48a890d177a14bc5b0878b0e163b22297c3411342243c6298e2105a22e9c48a8c0511b21a9c24d80250a823b442978d67035a1bdc77882e916ba032c2a787df1172011c31d863d043600e43e34d678a8233362bc8a2490ab00c4019865a8a5f00942f482d10d4e0d044d0890f122a24345de8c53174e15045b788550a7a22e42fb85f5122e1d8c2b3856501c21204248848f0e5a1fb4297863f13f626dc75a452f9b3a26ec4ff870b0a5e19ba3f6c53d05a2031c08787ec9977026c04f863292d71d944b548558ec61d9457087090aca12042488ccd15bd15061a089a1122a243c62986a705a215040d682e9017a170c3b18d4e8b8717542ad45418b860b446298ba70bd22b344da89f7169215047428af90bea17dc0cc45c385a2314c5d385e90b8617d42fb8e4b0ec62b442b289eb09222b3c4d581988a8317543b2854115b9170e7258765159113762f48b1716320d0426e890f1ace1d4226ec2d111b213745698763161e1d942b28ae3092214f44828b0689bb1754725855916922bf422c8cbb160d0dc6012885506e2271c505889d121e24345de878d0f120fa41f387050e161c445a185c316150dc6012837109ba28b25aac52d00b22292598c5970b1e043c08585a916a51f36168838d1e351f1e1688dc51da20ba45aa87e289bb0b441a086a71342243c48a890d11b2314c6028bbd174e1e343c48c930e0a1c2c3888b311a72367451281ad1de20ba42a780c71de61f1c7b8437185a2009419f87cd141200f41b8878d126621447048ad501960ba40d68aff0eca1d8c5728b110a7a38945848f6d09221abc33f84b1054a14cc39943718f9a281c4e18981067e0b446d78789126624c442888ab1b8a31e47048ad500aa0db41b587650ec62b94588853d06e2164426e84bd1c0d38267258dd59c0a1b8c57f4daf8e1238123e6c33f0d4e26844878915121a314c6028bbd0f1a1e2464987050e161c4459887cd1b3a15e45664d9d9eda38523e6c33f18f20b445d38dc5035a3bc417480cb13561f32598c2d10baa385467789218a823a1242acb1716320d0442a878d126624443a886a115fa28ac2bc8e4b15a52156515892118a62152490c341121e24c43a887890d2a1a843828b071eda2bf242ac34110aa1e2449989110ea21a14350857915fa2cbc5694855868231e46e283e910aa15e45694855940625f44df8e4b1c2e382457e473d85a2009439e8d9d0f72364c148c8551b5e0a4449089c3140e2abc1eb8e569243268448c87db1242399a148cdaf1b260b446ea89c3140e2abc56183d707060adc35480451662) (ReplayFast.packedGroup 6 0x364c1a082d1071e0b9c05e87f915fa28ac2ae84770db71604560417d83320e3c16880250c2205f436d878d126624c441a885112222fcc4328b7b0dfa0dcc1ba86fb0dca3c5409382d1071e210c5c682e71342068c0d28a07138a2d743f187cf114620f44038657048e1a1403b807b055e22641448f2b0a5a08742d580450c311b6e78a83e7071e0b443ec8ba705ce371405e86db126624c44888bf310ca26845bd8a070b3e35ec37d86e50a4616ac79e46db85a20e3c3ec82e7017a0f9c1f283e90f12324c3858cbb140e1b6c4d08887121e2fcc7084cbb8e220b445d38cbb13863dc4687ce51145932ee388870b1b8a0b445d383e707ca1a9c4d0890f122a2fcc6028b7b1af61bec39d87e71c0e31e641780351cb9315e2df85bd1c0d2fd62d785b11c0d221e50389eb134216ac5fa46db971a06946e28a070db626840f4890f110e20b2448c86b1255221e168838f05ce2fcc4328b7b1af63b123ecc84d17ae2ef449589190f1a1e246498b7b0dfa26843888b110df626044e18a071c0e16c43b78ae48db7024404a8a070d4e26845d9821c8c33043c08580d085231f64250417d962e26fc4be8a0306820a445698619109a2f5c5de892b12321e343c48b7b0ea216fc2de86950af205f44484619871e0b4430c429186820e3c3fc8afd05a21b6c17380bd0ab615742cf847716f62b0449286ab05211b6e1a08bd712321d443558695158233bc583445f8d0a0a464888750833300941488199149a292422f85e90f5e26544e982d10db628e43b283d707062f0c51f85f50bee221c51e853d18ae21346298863177a229c43d83731baa1e2c0cb841b16861c2415a8e1898af0e0c1688ba3998e0b9a36dc7af05a21d8c5d28a47146a1c241f2878b1266326c67f8bc306151b6619d8c5688bf292422f8a3907060f5c168878d126621443d78bc305ce02f42e18cc71479117e3d78763148e324c4998c9b10a20b445d28a3507ca2fc43ac8323061603846278a3f08be28f429e8e250e9a291431c86ad1485117e3d7875906461b6a11fc6e31485066614882d1004a117c0cc86d9138e282c58c8ab107ae0e0c19c823e8db338143d7876517861b64629887b17aa2e8c63c4bd587ae398a5d1c7af112a17a43b28bc30db221345de8aa90e161d5469a86b91c022a7c443857717a9221e3d785d50b86159c31780b50272036a36cc7af05a22e8c2fa85f70db232ec71e8887070624bc02a8a24910f0b445d389e313462a9c0d6888705d220345a18f710196031c0738dd51c0224cc6878a6e99770b4465d838305ce340e05e85c299772a9c68185c28db317dc2fa8dc50f5e0b4444a8e1717aa14f465d83d70706398c62f887d10f621e40d2874d10ca2ef41b98dd50f161b643858247136e27ec7614cbb912a2aa43858cbb1c0236fc5378e351a6932ee4d189e305a22e9c3b18aab0c7e32ec3a689331ba92f565508acf07ae398c3858bd510f1385e16886db8f5e1b6a5d1caa31c520f5c731889510f22e8c56f4e05955a0ce41c183d7140626fc168876515c617d42fb8e05109a314c4318bbd10f60dcc1ba878b0836163414682b1114e2d0c36c81971c3138163d7833907060b4436d8d9395a6186602a8a2a83331ed40cc8b190c322c040d687b50bd20b445d28bf10eb22a0c517832307ca364c7ba82e89b2702f40658ad70aca359e2ad855d0ba634e62528d0588a211f2655cb431ee222625adc5c50ab518665d2889515062c2c1f283271e01066630c87b5174a0664351832705a21ed45d281990d460f945f38cab1266214464d8b5b0616379c01b815703b21b8c1688b5b13ee28943b28add0bea32ea655c2d10f6a2e940cc86a307ca17a45a5870916b621345a78caa96b71d8c5ad46a394f215063b186e314f906663da8bc30bd20b446828933126224d44288c9b174e06641f28caa83331d8c2a087b5174a29f44ce8a7113b61a8c3548bf10bea17dc356819914f534163b185410f6a2e943e98d050e122d2c4ab8a711ace1d6453985771db9341653e8b4b17e21c2c3568b048d471d9453a46198f6a0b445d28a7f07ca0c9c30c8afd035a1ed45d28a7f07ca0b445158f7505a20ba405e80cb0b862b4a30cc7b5174a29fc2f48763161e1d5434286ad0aca2c1c240863f0e2a341222fc291004a117c30c8b1918722ac230cc61918721a8c63ccaa70dc639b260fc62f0c6a144416646a398721ebc32586a3183d30e619c8e8e983f3a7c3aa46a38f5e38bc32586a31266214416883010eb20c8c7478e011c861b6c490c57715411b6e2ea8e3e8d471e343c483d71dc61d5230cc7af155a0f5c1c18339183e1e3457e89331272214465787db18be106c10882090eaa1ab45838c831c2d117e148802508be18643518b01035a1ed41688ba515060f941938db71c6e24cc5858851193627c4174830b017a038451780cb15ae156c2ae8de50ba611f2351c7b5174a2a0c1f283271e061d5230cc6db0c321a8c3b18921126624c449a8851193633d43b187b505a22e945ad87090dd21b8c7308971136a289453c86e7067e31e41f2830b1bce1f8c07080e303aa1f046278e7f15b92d6e3da8ba515f629f451481ad064e0ba405e80cb0b862b42490c7b5174a36f230cc7b50ec62d6c3b28933195e326c428893512621d8c32586db0f6a2fa4432841705a22e9449087090dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x35ea029c199004a014c054820b051a01e419c8327089912761c782d117e621945bd86fd10d60dd437d81270b8101e625d849d0b0a0e3c16880790a1612742c2873f109a16ca39fcb7b0b7e1bf42de87eb108a0e3c37285ab05a2218c5de8d9306e6375400182468b6712744438b7a80f301e403a807b0bea3c9224ec585097612722c2c2d117ce2e9c1808c531c0221ec5ea44bb8dea27dc25d89fb112a1ab43da89e317aa21f442885239c662e3225dc6910e162e54730449d871e0b44308849d0976142e492891f1256214464d8863177a1f6c5c68dc506e60dd46ea878b17aa06940a98709048e211403e80370616343a25dc38f16f622fc43585b3135512762fa8c25175622fa146c0a904160a3424e83d707ce0f947008d0f01fa12ec492891f10a2218c7688dc50df61b9470385f50a4512ee1eb83e516f616ac37284bb07ae2aac3b78aa289771ed425d8ba51d4d0a36146849d87ae0f94226c33f09390a3605483d707ca082c1c782d11c02343c07e844d051a249442882e7017a2d6c25d85f51ee2394424e44bb954605f453a428d87ca0f5c22680fd1a1e38042f4861116f61bf42cf86fb041e047e08f828c893b286c3da8e54889b2a840be8a72851b156c2b38213816a036a107c5c10bea381a105c0a9138a280c4be89bf04161f641c782d1041e249448f885110c62ef45c682e71b8a0dcc1ba878b184a06940638153051a1fcc03e87c9108a3ba2107c38f05a22dec2de85bf175e1fac5ae88ed041e1c0c4cd884d10c62ef41b983750f1630940a9828d1685083e168820f10a23b6417380c71e65083e43389331131082e3ec8ad3140625f44df838f05a218441058925123e21444318bbd171a0b9c6e2837306ea1e2c61281a5017a02940a9828d0fe601f43e48b5b108a2b8c123858d1dad082e5698a0312fa0e3c5bd85b3117d02a61c782d10c2232ec61c80a90f1a24cc498893510a232bc5f9886519ea210c5bd86fd06e60dd437d86f50dca049c10987cf0fd62d743f1820b1036211445183271a1e083c2d5844d0976091c74d80770e260a243a6811300122084348866f1956127429644bb90a206940cb82eb0a9a1d32226c07900f63aec089420f98720c9c687812704261f8c65782d10c2211342e086910e16205c107421380d601b403789e301fa27dc3da8e37112a382a105c85105a20e3c1738b8d034a068c0938843106a18443e787eb16ba201c42288a3048e01dc03d8713055e0a2479585ab0c32082c3428745043a0114296420b8cae1d543da8aa6815332ec105891f177a1e2438580a918721bd4226420b81520c8c1f383e518720e3c1688b7b0dfa1bec37a86e51a1e380407e820b0b622fd43f587e30e2221143c487f1089a24cc4988caf10ca205c1238379041f043c2c587c10c821d32105cc3907ca0e3c37a80fd1c02343c37286fb0dfa2dec05483e707d2084c2df8c5709061f3c3f5881b108a1c443c4893519ea24c44328933195e0c8c61c82d10fe2113440b824706f2044c06382eb0416083c33784f90e89084e61c80fd1c02343c19182d10c22170409881270fe211343858789126624c44288caf10ca0bac40b837904263b52226c33f064611347504213841e0694109833f0e9e0b4430887110f1224c449a886519ea0de43a282470a4a211445b8584889b1d6c3da8e9c81530f9c1f283e918720e3c1688d0f1c0203f40548925123e21444318885177a2e341738dc50f12324c0d28711168620fc1238379024602945ae8ec50f8a16bc72c8ea481fb278c0be89da81530e3c37286fb16f61bf461c83e51c02343c1f382d118f2381c3e787e70fd61c44403882f108a1e244998931126a20d44288865171a0b9c29181a5015216ac3e480d10a8612ec3a6844d0c82142c0f4873f0e8603f410e4e0192aa05f44ae4d0f934605f44ce4c7987ce0f941f482d11af6049c429884d180a218c5de83790f121c2c388873b0e6e343c1238845108231e403e4d0f834a064410b4cbb871e0b4430889bf12fa280c4e2878d126624c45f9886516f63cb41b9837519761f6619c83270fb132ee09384e50fd623b43f38851071e0b444cd8b8d05ce1c0c0d280a50da61f247418ed90b8127161f283d70fb329fc556817d8f6a2e92029c199004a05f43ec89c51e26343c3ec89c5140e270c4c0838f05a232ec2fa85f710d6249448f885110c62ef45c68dc506e637543c581a500a521ae2fb85f5071e0b445bd86fd0b1216bc2d8837516ba21ac5a189391ba932ee3ec89c5140e270c4c0838f05a22b9465d8925123e21446c982e715aa02f45ad4cbb8fb2271450389c313020e3c1688611117e364c4268cba9b270e3c1688863177a0dd46ea8c2502a63c8a687c7d9138a3c4c6874d298dca2c42687c7d9138a281c4e189811a1e2f5c4958b7b0dfa1b946948ae50bea2fd2694c76f1621343e4e28a0713860e3c69485f51ee2281c4c08d0e9a530b4417380bd15ca2d6c56a8cbb80aa28b24e2c38f05a20d0435389a1121e24544868bf318a6219467a8bbd16f61bf442182e51baa35ec37d86e5034a27141b983750f163d840a98f2b1dca27ba4e2cd7b05a20e3c42187871cc21f8c291883d0b123c5a44cc3730d9e1e2a3ecc7d9162d221e168838f0ff3154417347d9868217a43ec8bd712321d4435586951a522b023ecc38f05a2) (q (ReplayFast.packedGroup 6 0xbc01883b105f922f65ca80208aa3004c008800f117a255c2a8895f07a222ec1ee876d131522f645e886d12a60c8c6d648bd90da254c2a8895f005e004c008800f0062258c64d887d1a1e260c17d82fd06ba0e0445e841b056e25fa4b1c0130022003c4b189779a1e23c24b1c9570612074c4368953005e004c008800f00620bec1ae88bd119a07744bb8b9119f6258c2bb89669cab16ac3bd4e51856e3916295874484d30e541728269083539062da8b7a90db21b44a54e3f8fce38f641381b29c6f14143344e3590f62fcc62c4e29905e079a70cc39907ba0b3c19289331272214464d87db05ca0c241048e118732106a706c1a91e6138061cb8ece98ef0c941e88c7699771c243c54cab8f1a3094464486d80260044007886d1c3223c25d1c0e117b921b6436896f19f615cc4b3486d99f6259c0658957059e15444af832505c225ac1738c5310da25cc4bd87a913160f7477e497b8eb21d5435d836092d7004c008800f07320e0c47f8767117521b667d896705c2004c008800f10da2e8c47f486d8aa21ebc3ac875506c21afc65545518aa221b442a8972919f167c3bd47198e321fba436c0130022003c467886c91a70fb418581570f19233e0098011001e1bac3b888d2913b0fb4072830a90db1d9c47f43a5874a1f3c43645518aa22274467894a92b7004400780131975233e0098011001e23c447f88cf0afe3832467c00f0022004c2bc88f0913b003c00880130aa223fc4bd898b12ae22744b7894b0ae632ea44ec95b07ca0b5c4b58011001e004c70888cf113a38a43d888cd1c0222e442d830903a61d642bb835f11a222f45c881dd118d3806008800f00261ec4700876311a5380631c863f12e622544bb496b913a14f44b5455192b625ec4ab855112a6343c70089829a1f004c008800f19f6343c4b3490787ca0b5c5de8b4f1c8a36da2a8c98b07ca0b5c4a2893f00460e3c714855105ce21344288bbd169e218c492878b1b6e3094185829306ea3cb45bd81570fde139409387e28aa30e3c1f282d7128a24fc2a88b7b18a2249448f8c9b177a218c1858c2506ea028c07a814f101d15460098011001e167c2a889069c530ca44a5442385f6108c17e4e2190c20c3270cccfb0af2259a1d1c7cf10da0e8a700c02f006238024bdc00f002600443b4897b0ec223fc01980310cb61bac4b94e17914e2432606c1dd066a30344d04e11805e00c41dd82fc9c1b22744b74e059b5a254a700c35b05f53716383863f17c936061f48d808257107c095841a972b00cc0188b9499430fac149878a920f32844834d9387ba0c22687c579119932ee67d8906995715dc4b1406180c200b4018823504720a5c1644c79856e085a62bc0130022003c5d14c0b8dea23fa5f3c2b712452f5e3da8c54975f12bc70684b297471bd40104b958dea196c4b94b8787820f0c0344b778712242a5acc2b70d4e1d1259fc39d02ee108226dc74905c905860b0804888c7136c23149c583a633e24a6c63d05a622e2476c351063122fe01d8b5d110d22de5a788a706160c2432080e301ca2d1a44cc16301e1221e282886b82b22d0a421c0bf05aa0b9a41fc55b0aba050c60548219bb62e1a3fcc63f16b11fc635087508fbb005c00c803e8fb317d420c47438aea287239fc577158516ce168838f1c35142e3ee8b7a89771dbc669859c890715a428d879a83331a543a841978bea1e220a9c579145d02a629e859080f3243c3a84057804a06640298a4900f226544a689d3071e0b4405481971496015c3c68dd50f163094384870b148e29142418925123e2144431837306ea054c3f4807d1686206c4228585171a0bac3e68323018e044c29e874d1e1639d4521405792622fcc5bd85ab00ad065e054899513a60e3c16881970976249448f88511222218c5de837306ea3754612850a897726544a689d3071e0b445bd86fd0b7a16fc5ae84bb10a23d443fc44bb90ce24cc1ba8dd5184a054c5a1449d96ee0b9a0cbc0a9129a274c1c782d10f1a24cc498885112222fcc4328b7b0dfa0dcc2de85bf0fd620a425d40a9932a25344e9838f05a218440548a4b032e12744988dd50f1630943848a470906249448f885110c60dcc1ba81530fd201f440388450b0a2e341758323014a048c068875906761ed451c4585831a098c1234483932a25344e9886b0ede28fa0cbc94d13a60e3c168878d126624c44288bf310ca2dec37e837306ea049c37d86f50b821f3c3f5858b100e20a43a6819703662e3417580ff0c3102a64ca894d13a61844054878d0f16127448784828a17054c3f9882709773d4459a82e5031a098c0d944838e6e3d443a840a9871e0b44499893110a22fcc4328b7b0dfa0dcc1ba86fb0dea049c3e787eb0b82201c414858b0e9a065c0d982e505d60d0c30c407987ca0f5c51a8a3902fa292c03c8a491ea202a2226c699148502a6054820f8af2284a054c38f05a228f40548a3d132a25344e9861116f61bf437d86f5041e290c6bd85b117ae28fc48c8b3f0ea21a9451d428d831e06ca105c38b149101e65258a491ea226544a689d3071e0b4403c8a3d09062e8a03cc38f05a201e4054c92510a224441728751166a068c34286a514862f1451d4079932a25344e9838f05a22dec37e86f5148601e43c4893310a22444172875103463d4a03cc6fb0e221cdc703875116ee) (ReplayFast.packedGroup 6 0x3b3622c84ae9413282453c4ec9854a256a739c0ef0acd382e2b98a1692b7016c4ad49f993f22c0202bc2e100ad37163488dc480a7081c0294df58f0a37d2002c2e100091cbe02d813500d11cb6396808d0e5d2cc629e8b3080af081c02b40538f0a014a606c695181937d61708056800b1e140024cb9807239ca644c9751c15221e31f8c888047025c011461b8076221a231c44308c5099e133861a847b0a7477f40818a2a02020cec19d0479226605c8898994b2c14630c6e5160d282637a8a7e93f337d458949f580b6005400c8017129527b652581f5161127a602d8c6092b7005c4ad49d185ae0c323e1c34d07fa0c6204dc3e51bcd016e4e889e9013627e402d89f50f86282465c8ca513d9234600d81c111a133261cc832519913b1e30785649d8b1dfc3dd4a0581b6156a4e8ca0513a13b0e3d58c54817f02fc174405d97a6017210fc045068a087a75ec01b01b53aee4688e830036255a60ec5f118393ad6065832905cd3a9e1c48be69d4b0f745c28b989cf7071c1ac82f69c43156c05a856699fb0f744b54bd983a62f62678c66f19970b3c71088e6993b15445f34c87833a0732625c1ed06312c9e1e88c8694230b3c1864a0d87fa3102502c05b0afa27d24f2c71f0f160a3c2e449e1861a312c10d49dd803a036a4eac4a50ad1251e66b878a91fb20b40f447d398a60bb23e1c05b1995178607680ba8b9318dc33540f7868e1fc204fc3dd0c6e1a2c0ee8d2b0cd5026e3e18c9c8133077447140838bda2e62040c455093101fe35b8c6280bb1c4c3a2405b940a016c4f6805d13d2178479a89f90b92251a02ec05d19f9017e096841c80bb172450689e519e227841c487d30bc2016c4f6809f01361ea43168a110bd20f5c2ad809913ba36dc16b89331272326c3ed805d13a20c2c07b841c80bb277420b808100fe0174041805f164e0c9478c409999e227844f287d30f5228441eb809b0bc2027c31685e9140a1724506838911fa27444ea8099056e39ec20d48fd8fa628141ab8d7311f933c650285c919e22832750c399059e0b9a4f2c7d313ca1ed467e4e9f8b6216bc5ae45e180b627b42e285e09d1f0e74742c5bf0ef5365e198830e996f074c4b549d98bfe18b204ec6ad0ead026604e809906460d1419d89d513b21bd44fc81c70d7608e2651c71307d61e2a5fdc0cb05d927f61a98d3a92831c7c3c548fd97f627e243bc6a90fab01141a2894080b727442e48a0d013e026c040807f0106016c6518a090fa618b43d487b50bd217ec50889e5140a21dc2d5857713d232dc4fe870b0faa1e223d3c39b0835172604f809b0b921f4c3d787a71412365c47e4b3b8d622cea653c2b7084123f63d989e51422329c47e45c98b92178247eca110f8627e43d989e5140a1e34499891111fa0c8c1a3833d13aa27640e3877f05ed23f667089e911fa1d42741c2fb016a2342736c26b0835399e0b9841c9cbb02d42b44e598aa210725fdc7af128d0a561f9834d00c6395c09a813906fe10d43b8829517f60bda72bc34d05f138161c48a6c9bf729b454e8d151529372649c8d9d8fb6106a4abc31d12ae0c6a692c141185e348e00e80dc9a3b0f4416b89231a1b3ddc1b94d0985ee33ee1d683af00d12f4e1428d9c972b1ad45e54b878ef61bec1c987e296c70d7401e4b538dea29e22a1c5431bf526960f9867c930729f44bbc6e514fd25ce5a48ba102d603c2309c9730c261dea4b9c92b0fb63baa143c78b184a25fc1438b4291df2ac454d8d0d15051c0e02c88ef0e0525be06b80d9023525ae1678325061120863838a62801f003c4104967801e2e1a3efc00f0fbd1f7600787dc907f003c41f495f801e3bd24adc00f1d99254e0078ef6810f003c0434085801e021201fc00f007d01060078040929f003c6e44043801e010a4a5c00f1349240e0078d228453003c11448d1801e3472463c00f17a521ae0078b6280d3003c034485587020baa3aec4e909a10c7e13c82c8847b09cc12b41018776109c09c82f880c304f40c3402f86560b3c6928750805b0d64684402389f621aa010c1db1dda19aa009c353063d0046077831a801f00bc0098011001e00844a9802306a225da011ce050043008401189830646004c008800f19f6259c4668101005a0cfc19d88d112de253c48187b50eb9008e1a1894a8043004c008800f12b600844788579129500864ad802f00260044007802d12de008c4a783570202234435f802100c22d4c3af402d8ae6252a011c023005904062bb894a805b21544b980130022003c3ac87af1729008e42a8973035a256c01780130022003c1aa88cd12be15dc06588d1005a231c011868b106621ec4b58021056e087c0808420806708f45c6402d8d6600cc0168491095d25163d78754927f0e540d782ec804721544b981ad11b2314c61182ed05d209bc1cb885512e6251401184e308ba24fc3f14dad8bee1e32687c0ef0641315e3db843898171c543c5493f927e008c16a82d30f812e5662b88fe97230f845af4b5390aa25cc0098011001e1ec4605496383ea34ec4b1822e9317190432187c892ff052c0a6878c92c70a6416449578546080246fc8df0e8922f61aa8bcc90db0a94100455197e621ea141c28f05050ec60c9818b05c90a0e141841a8063028c5a9402f801e0044009886d12a6255c2a882d7117600bc45e88fe805f))) (q (ReplayFast.packedGroup 6 0x4112824cf5d208f0d3417b503f803e11ec1d5903ea08b022c821c01f0036167408c806508f641062528564a07f0684033825a9d7f3afc57a503d8eca407a815d02b159940ee302859ca07337a43a84dbb9b762c8281bc5150ac940d658d8b0719aa2c3a819cdc7145140c657d8cd515f140be3718b0499b7336c57d863f15f140b66948b16a05716d45754e93959a3a4c568502994521b8c512502794d2409678c8a64a0470b3c2815021954215e450d501f939227e280ecb130dc62c0280dca650736298a80ccaff1d6f2c5c37a8b1c916f22dc45383eb1d6d405e58585ab15bd0f2e03280670795405634485c917761d42809c1c706b20bfa38bc1db0e2e19aa46ac6010bfa005c46a501189da13c431a4ed78c7e3b5a807c79b0ac93fce0f78ff2a01b19ec34186b103fd402e0e386b10cad40263718a7ea00f29fc37a8a82a00b1ac433e4dfd821637f2801c3471cc93ece2488fb29fd718347f550018dd629f27f5c60b12b51e862a88e2c8ccb1e8c33283211faa3f2a3cec60d0c161e843ce8feb13e936366c68a409fff2a547fec6e5152d3fae0fe83211fd6158c6e64ffb8df632227fcc55d1372036a7fbc6210ab11e7e6878feb080e1e7c7e886828d9b1b345704ff5892a010a332c0ef0cc93fae68783211e6619947f5803e8e8715e43a14d0f8812343a7f9c6b10cfd3f7e24b83fb07f23f7a7f8c6e516413fbe5818fed8dea2c827f5c4950d053fa65a485111a0d3f9e7f38b1a91ab005400c88d49fcf3f8c58a4fe5858a096a7f1c6e316053f861fd89e9069a0fe43ee831c9fbf005c7e84fdd8e4e1c943ee4fdb904e1f9a7ecc6e5148d3f5e602821c9fab183407786790ad936766ce892a9fa70d3c69d4fd1892a125c00a80429f9f07ec00b87291b493f362b6849713e9180e0fe895b0e52180a7e5c1fd12be15b27e4c6a714893d361c48f4d1f3221ea7e3cf4b161535463ee80ed03ee354401f4fc5846e08d413b82c89f870d3c76a4fc19f8205047a180dc9f833ee406e8fbf80d23ef623c85589f73019409c8fb89f770f24032813b02863ee6166862c9f6f2afc3728ac09f6b09dc1634fb38d6e1a027d8cf430ab53ebe0e082fa9f5b07f420383188ccb1ca439587dc8513072432d426383160a2413186649f570a5c16347198e361c627d4c5ab0b293d761dc83b700d120ae1cc828308360b9413482090ccb079c41581b280630f74332864100610a1e1cc887d124a24cc708841d18b209ac143812d1eb93e9e20d8c5b05c93e961ab803c9f471afc1ab875a9f433e8450d8331142d3e861a4833714dd3e7e51483491555058631a81610c5500c61cc8325059e1e2c49989311272214464d8bf30fb60c241858c5904d20b9c1d8813109ca00c27cec1f51419335638a8cd519053e6e5f98c069f332fcc5dc4f97856e22027cac1b905ed113e2278e3901053e4e497863718053a7e0e0865a9bab0e241eb8c07083a106c2d785b11cda2d741434bf5921e24345f98bbd1baa3a7c5fa8711032d2fd61f486fd17ea1fbc5c34e9f921a2ef46ea890f17e61bf43c68c250bee1fbc5a18e9f170d3e2e01e84ac83230f440c84e1784aa005a1dac63f1c2d0eae0fd81ed0d8d0ea61d583a900d10ece1da83b300d13e1e25c8b5e9efb0d9417b4f7b87e60c62479c78b184a23ca736c26f1cd93de619682d903aa364a5b1cb6314861a5457c4b638d121a84522405b80b62d8a684c05b1a11003e02d800e92cf016c4b347df80b61f7a41fc05b107d257e02d895e92a7016c4a9401780b6005a00ac05b0029006602d80189207016c4814d2780b6349a114c05b0451231e02d88c69707016c5c1403d80b600f2025c05b00952e0602d8b8080d3016c0344f7784de0e8a7bac05b0ba217340344f73867a2cf270bce1716793dbe3b0876515d1210e19d88428fef016c00c87f69ed7146c28f8c8e9ec72c6c1ee8aac9ec32e2c5a78f391ebf1d241864f5994ee07745764191866206427abc62f0c6613bc166419183221d427aacccf16e20c2a67dc05b19f53d4e13d814307913b3e02d831d0cfe3b3c33e4f4b8dca2c127a4c5671e8f02d40784f45854a07fa7a1c05b0ba6175c0344f418f2232c42e44f3f8ae6286245dc05b002e005400c88ba9007200c4064f3b86ba1d6212bc29f04ad3ce60ee86970cd91fd628a845509a1042635a867c818b2d743e280c502121fd25cbc6b7172d3cce07683209e6306ec6e74ee982c63ba2795c13900913ca609c862c9e4f17f4792c48f0ac93c8e5328f0114bd3c7619b8a509e370e2472a482b9056208a1cdc6e314bd0ad61cd82b508353c663728a629c4f20f43f1419192321f6c4868b4f121e21945f9838905ae301c37e8de706ea0dcc27281270dca1f8c14181911c4d3c5e07580849e2b22e477e4f1392622d2a188c3e505ae0c42785c2cd0c553c1e0128a52824707c4620400d82460032782c1fd0cf93c0e45c89310f253c0637a8a689dff146c4f44ef7975636aa77aca5305ae2942640c32519013bce37a8aa69ddf2a440d68a369ddb2a5c775c6f515213ba605c81189dcb29545288a1514a63b8e19783d11e991f7602d80150fb93b7631b8edc904329944108a609dbb19a4345868714911bb63768acb0b562b6a76bcf1d199d3b560f883189cc724bc62d8e6291ff016c00b8019002a23fa767c1691701) (q (ReplayFast.packedGroup 6 0x44461e88a829deb339477a4b2b96560c6a887c3e514e544360fe8320a2171814304856913622cae3ee8f81129d2c965928b2b14a144261f28a80a20f2a242bd8a8ea20b2a6c1f28a82a20712a4315510195362c2c5898a830e2a2d2a81dd03b01ae00fa87fc59d0c5a056c84750fd95220f5c55350fb95360f5c55850f9952a0f5c55550f78b3a3ba42b350f5835a29a2879c57115dd43c61e88aa6a1df43343bd86eb1a2d43b67728a5c801f1dcc00750eba1d61c2c3848b04a1d72c1c38a8b0ea1d30d6c17c429f853e0a6413e50e795a243962bc8a28a1c705a43ee44bb963e2c445258b09162e12ec540400f8ede003a868d0cf21a22dea870ca9916f6299a281c3350a05437e2be8a1ea19316dc57b45e78b9601a2007d0c9001d00b62fd802d0bcd003e853800ea1af0d4475d50b793d21a0a6f8c7050d05105606e82fc805b05040a182fc801f42dc01684f121ae171423b85cf0ed637c435684150ca6003c860c6bb1ed53ff654a8ffd1535003e00790c09be317146f84415882a437624c8564882b022c20a50db869e0bea86cc6e51529435e0169041185d43565458ad91bea2962869ceed153505960b4816501760212868c89106e5433e1c7838914a943365488c07154d42de85b90c98b3200b217fcf5d05fd430620690b98f76317227ec4fd15e942de01684f11a72159220ac08d0829422654d8a8315622c2c58c890b149941968178af8805b1dbc0164e5d99f60bf246bc3310ea100b63b9802c89774234189ccb11815021e1d8882a805b1d941899065207a12ec3b5802d08e211dc46b86ad211210540468087093239742ad508987f2422484c48d7a07a00b423c847708e21dac18990650ca612ec1e78685217210541518299010e330c85b85e911ae42fc84287510646012c11750b7862600b425d876b20ca42dc85cd06521720fe4832909899873d7466150b7882a0234669908e801f0d3400782f6805b1dac189903d0ca642dc01686ad0d761ae486090c9219717ec7b550c986b60bdc2128c54a18f3fd43c68933126232bc5f990a9218643165898a831616345452650c38ef616d46cc50c1a0ca1054046900ea17f40e485a48d7921a2ef43c68ff4805b1dac85b903d09760f3c46b85e9005a17ec34290271fea1e344998911210a420c3a8832b13053fd684f8b20805b12ec81e83130ed642dc46b9065082a0a8c1538ff5217e0a6415186c7009600b285fc653094a11ac4a78569016a108a7fac6af0d06158c6278da891af419420a808d19a60a8c153859d11ae3fd435e900e9feb41043634dfb952637ec51b48d78d06235c7fa50b78626419425d90b9216d42f639989f4a1730fe4844507da0fa2a6a786cf0d14d542de832831309760fe485b9041212e42e2274c4e908a611ea84bc567212e159285dca930e162a5a85cc7dd0f3615b285bd0651fa2159285aca9921672c7c6fa8a66a1532bc45768aef14ee423452049d59eba0bf2189c76520ca1dac20884bb05320a7c81e8653062611c423c80870ab6035c06a83c504fa01a2189d0a920ca1dac208903d06261aec4ea509395362c8483ecdf514d12756151840d0bf641f45c98f6a862727543b590a909764194208840d207a17ec849831321062c72849c4a508d6424c2b443138bf64194208808d05320a8c32983cf0d0a0c4c025822f004a409c5438a99067a42d2189c40d062642ca85ad0a1004a409c3a88959133e277c5438911050d42ce1b386b10f3615a24eac76b2152419420882a3207a194c20685fb13aa42c6741831c93ab103418989d51b5142a683290a8a15f2aac856c6e5155941960458cd320c942a63b584bb08220234669859d11ae42a2855c2d107060dd2854c411010e429e22885649ed73dac852d0a1214740946fa8ffea143009454e509f962a1b9458d4ba99752256284ecaab18162aa2205c08d08153bbe7778a52a11f423c2ce509b950a0cac53550998ace15943ee909781da124c021509586ae1d62849c0ed010d424655f8e4d15dd423e7f2855aa11b07743fc4b2b96562a041928aae96572c94595508b952a2a443718a96a1131814843c019002a253a7f2c0b71fc942168168b1c9e7f2a2c79f8a8ea1072b5c2b88af49f1f019403383c889773e3c25d8017053e27a48408653034112ee0b68165097542063b7903ca0ff0adc553507d87f20c4c4c7507b8afe28c283ccac520ef37e457a507584a60682839cfa10ea12cce58b8b3315fd41c65218af915f629e4605906f99623452817d02f160d41b654c906b951615e450c50699642419e58186f5163541960b681650b39418e2048407002d3e3e7c784a50c0a1592830cf6b208b0094776503ba09203640de80689fcb04d408c4f8f81161dcc046876b082a1044822903b0ca611e482486051f1d0eae02586c707560d4c0d08fe5045d3e3e7c790370b393dae0128a9a84b70234045801b0ede07ec0d08f6b04b6018c08c859d0a2a1464647503b81161dcc00f801b08fa0194274811920751f2e16887caa0bf2c3c57e86eb1631411682285150a2f145c2b2505d8dca2aaa82dcad11adf35bc569505996221b9458e50578c7e19aa82acaed15262aa45308f8d144d414e54b8aad14ca2bc427a8a2aa0a32c7458c8b13149a2a0c585904f8e0e413631f8c0ca0971b945774f599eb22902822c7730c0a) (ReplayFast.packedGroup 6 0x1ab41aa831b136213a40778f7f0b3a1814595422b8a2e00b435d86ad0ed61a143b7822b121611ec590490b96ee3ffc6fa90cf14ca153e5308a3314aa242c528422b805a1dac35686bb0186145c35c876f0ab63dfc11587bb0eb20c8c274859d0bd2429454d8b19149a2c845588a690a9e38e45ea422b989e03bc1154517818611e401686530a2e2f261ad8f5d05ed145e061802d0d721ab43b5800f1792145c35c86ad0ab6036487b8dd78c1218147a384990ad1371e166808b0a22423a62bcaab14fa2c144858a468a2f00b435686b901021dbc28b8cd296ef2a745868b1b149e2acc5bb8a84979330243b78c5d0f7613a48aa822a89d3166c0408564818700b435c86530ed6048461784e900ca1dbc06186bb219643da20ac75302c1030e27680650d7213a461786bb0d5a194c325868501860d6c17b841507022f5c7fa847b21ee17a44a990c7126632bc6fd83e5130510561ad8eba818701943428f8f082a0bf417b80b706461d4c1a881610b3a3fd42f4847b1b7224cc49c8caf0fb642a46fd89830186371c7b28e9d1a2a28e24facaf9148a2aa44978a6092973a4458348f1957e423451d47a195520f4453d44fd89fa2bc2318c1ad179224ba08ccb190b6a2bc2016c765023213c48408653005a1abc3588c2f0aae3dd42e2876b12962a6431889d5004918c658b8b1f1532292c58e859f155e0f5c31890e10f42299a318c2fd05f609d43b788f10c61252e3b59081005a04643578c2f0b8a155c35884f10ca6003c62b86b10b3e1a146eb8f7505fa09e413a85990ace159433b8673092e0aa488f894b01d627d2478c5990ace03b418a81a111e13bde77b8c0698af275462b402d805a1dbc8424e19980e2eac676402d8ed60464840802d185e37ae2e28da89bd31c2c676402d8ca61a1425284770d7a00b42b285e90bf600948508a3715262a5c529870b068234026ebcdeb0ea2243c5f98dcd212500b6278802d2081344e0ee8d129b9b1dec8678a5318b22a1a099d0cf0266294a6dec77b1a2e1b9454b8c07155904663b28118964b38e467649779b563b9c3c4461399da295223dd0c519624402061ca9516262bbc5558a47018628a21e5c715110e320c3c4803b051e14140ac88c8875704b4210425b8f1a43e438a915a823345643b7876b2102003c12d83ab07960462214c5690ace146c24c43cb9b5208ae2fd908f206e334a08cc3ab0ca613a423d80650c2604644bb87b71fea421421483cb030e08aa214c35908520bdc2f4838112a624c45f990831c12430c3728af092ef17ec87b411988f6019434281191fea10a42f489531266244484290830ea2375c704833512ed10a627490f682331b1c23d806700ca13a42fd859d1fca3ba408c856d003619dc3398fd104ba0aa48b082fb08520bf2309c4ed09d2194c3428f8f229a184c7fa86b121d642146de8b250ea224345de91011a6a1e2c8ab89828c2713a43188ff51b7a424c01290270c2628dc5368e19150d36f617b83230ea224345de8db90bd2444c2ce49539b7a441c54a463195322c445258b1d163e2c5c5578a810e1233b471c8ea68977428c84943ab8ca61a1435786bd075643ac25d8631228e452482085e91a020c8c17b8de88c631a1435786bd075612ec82887b9220618c485f8bbf0c2518c63dc91030d5e1af423b83ab0ca61a1482085e922da36e4191893312620bdc6578bf3227112ee54c910909750eae58d8b1f162a2c34527904f1509096e8ac876f0ed64204329800f2216096c363863112a60d4c4d880131f020eaa4a9c7b91b522d6c2fd862f9e5618ba318c6c709d211ec276863106a626c40098f81207d18c603286311b51096e329800f12a603b401f825b19a642f46e78dcd0ac6423c8214953a21a254c19046318bf618c42ce510b8d0a1294357904122160c8c8b6516fa1d634028b6c5e91fea43ac6809084a2d71b945145169952a320c5495167952e37d45325165952a37d45315163a22e156a05cc0b9007d4586849915fa1463fd277ccef91539457654d8a8f0b6a2a2a8adca9307ae2aa28aac16b22a945663b7808b19a618242ce81630acd455e1ee8a86a2ab058c2ce514ba2521e22883cc93152d315e01291068c2737ac01289df151e294c54e8a6d150e452c1cc83dd0c2508ae62b822b0875454e160827c802700fc0208012a2a329ac19e8ab29dcf3b9c556514f869e0bda8a6c7b90bf618aa8a5cdb913122a7458d8ab303222a12881c5fb2205452623b86bd08ea3d7486a8025216a15c45475147894a44828a2c37302a2044a8a1cdc5142509ae1358744a2832aa46538a44a27f0de41ba828b048d04ce1cc8a8682330464032813308f612a4316513d95de1fe4576513b9532292c5848b17155e2ddc54051398d0a0e047c7847b0d7a414486190a883633f6c0d85137955a0f4453f5133a26629ca83fd07f148544d616b8a809b9b27d46e6894a893b12743a8513387a22a82898c3651325402653c900914f944be3b7901ea00f401c53c512d86560d0c50b512b95222d2c53c5129a24e1c2c53f8db7152d449e5498db714f507ae0f581a0a24b29fc532832b05cd06de0db81a0a247070c17b51218bf61592318c7b90c62056c0244b4196822baa88fc1bd034209d417e511d950e0f74536511b871e0de288cc569222f02d44a75115996233b2889cfe505f9)))) (q (q (ReplayFast.packedGroup 6 0x315a398c08b01121cc236fc6df0341463e8c78a93152e1c1c54a51cd8706127247fc97113ee2bf45488aa7032229e2200d0cd0ef63bb437a838915590ffe1ff840111fd472e191831ca3931dac02b51c787fe1e8a8e2ca8b229a379c53950ef85ae22e2821d0ef20561bac82151a794862a9c6898a78986b044c61a82baa2ff2b148bf91a6a38705240bf48839106302a8e0c6e3145146fe52983431431388e6fb8e22a37b1b8c54a51b984f609e411751a395520cf453040578eca015a6a5d1bb15a5015e6a580572346270480c51a39a96015c8dc9018a28f468c5764f899f122bc26a5c05720321b046a59147199b33345664d4ba2ea46f402b901902a6352a8a3d14722e546f637a86eb0ede2c3a8ddc57914552fe62408bf8a3733afc37a8af10dea3e226f4cb19156237a454d413b827204ec17c51b79432286c6038a2ea36b0b4445343f587520fd421d51b380360372009c353189626c400951b187060cf420d51af951e0b4452e51ad94a636ac52a4bb5976a2b128d5c3ad224546a6531838f1529469e5448c07153d332e0ee8cca8c3b25fc30e4b9187be2e428d2ce391b551fde1a68318880b101420187f6a34715fc513519da33a2a928d0ca8f233f15fc50c519d8afe286a8b4c093012a107a879cf5d08713f1e1a6848f091a3f844d88b2a8b93076c38f85c880bf24643ed890f17e60e7402f877a9d0b00ec01c866c9c1315e450a47a785621e9a6f5c3a11d09321e1398c8697233a3c5c84d7f99da23363b389de89771bac50540578ede1d947fa87650ede421402b86bd001e11ec6f5855888f71d0c6bf40c5994a2c2a02bc00f0eca1dcc3b784bb051245dc02b87650ee61dbc25d868508f60d3436380c50ea238247e388cd0dca2b442fd90f29f8f29341a58a2e919b1d443b787730eca11ec7e38a3d0aca159c2bc88cc9f8f0d2c2b28567119b123407688d111993826524834b145503161a690eb122a24345b78bbd2302432c1e78bdf063203840e991691aee3f1c48a8cf51cc20f9c5b789190ff219ac33789bb12f22c4c56887470e921904321861b0dfa1bec0624d77960e320c5874057801e015c68586850ee61d943b790eb1c1235dc8cdd05d156135de3b287730ede35dc8758e09121a2ef48c08ced21b243ea704ca97155a29246768347192935de3a88d6f868e0d2450940578eca1dbc02b86bd001e196c0e28d770ab238243a18d6e80af1dcc3b7868500ad46665458ced1541465e00785588c27184c5295195952e2d2c53f51938b7e16f43f1518b8e1629ea23dd0eb08f6463c8c5875113060cd48c8cfd91491462e875890d177a462a8c7ca93152e28dc54a904d14d9463637d8b5c9673314c59c518b9696260a59ccb39171946161c782d106e53a1e1a08e869d17160450a44d983b613621e5c17716bd015e2c3805713ae294c5318a61146600943088e8b122a24345b78bbd0795015e02b87fd0ea1015e2c38915121a2dbc5de918b004a18448c2805713a60f2c523518b922a2dbc5498a37152a0d0438a8887231334048c3c4811aa5461602b8a44a3071e343c490750e1641c28c0d0eb0f1544068808b1ea2ff2b1455a85b5157145f65898ccf163145ee83a91798dca42f28bbcf750ab110c631584310c591fde00a87f69aef3dd46bb85e78b8e179a423c1c91cb90af63f78847057945d600791738b8a15628b8ca4115de345453b43cb8796302a8b6c27b0799408e19a9022a2b31ab480f51559b7e3be28a9cb1f15323864557514d947a0774539513994c631645555111a2222a6a74cce991595431e5868a4f162a2acc5428a9d211a2dc468950c194922c1c53f81dd206942b65248b1915fa2a5c5328a2b035a0cfc01950a78dc62b325e4c43b0ea610d25abca8914762af45388d13153d181e5758b5715e1003e00784510eca159430387730bd2003c3b790a7227217ec80f86850ca61ab435d846f21822f2486b8ff508f6254c4998caf1bf636fc8638d17071242b28a4c51f0e65410e8218aeea27311c480f51038752440c03450f795762b342bb8a24a14f003c853876521ed447e55391139556442e3718aaca1ef003c3b7901f08d617ec6d44d77a1ee35da878d0f11521096e12d8788a21329640d68a3ca20f1e3487a8c9320e9440e1259152a2032a041ee8aaea1ef15c42ba8ab8a1eb2aac5cc8a7ca19743ac3c450bf95b215e451850bd94fa0f7455550a58dc62a9a851c24f0341423e1678dc4a11317a46805083a1ea2932840cb190e122c8283acf6314fd41c655483dd14f5046608c8ad2994f2c3c5558ca7148d003e3b9800ea0a32a9c3718aaaa08716d4568503f802e07dc83a8016a06f15d4562400f8eca003a74ec6e31521375e5858b01163229345588a8316ef1c2c04f42ff96ee2c82115c1fd0631030e88b8956801f003c897402d94f20f94838400f8eca00b435d86ad0ca61dac0618479001e155c11582fe996b2a245eaca8f121715f450c45999bea29945308a33142a29440ee870b0666145e1f28cb5169513a6385866e85ff17143b790c084571a14115835b05fd08ae2e287bb18ba1d64191876f05fa16641c085650ace422424080e116ee43ac1158a3715262a1c53681dd07ba34b2115d0eb1a6a24cc64d8f671305003e061802d0d721ab400785170456156c48584e91efe375c2ce490b8d72) (q (ReplayFast.packedGroup 6 0x44a63b287ba89eb47e43b98d2d0bd245fc35f8c2d1dea48149058d33126624e44288c9b195e1f6c937912924062eb427a51298ee647e48bf8c2d241634b42f48d6312f60c8c89487ba89eb3bd493684f5121212042b480e11c1649c61858f6722ad482e54e8ef915b2482c57b51299dea34cc4998851225249be5478acb154a288c52e83830db144a669989390fb624cc3b1926d225213d2936d10f1542287c52c8f8d151544a64288ef50ae6286450d8a1514520e0c712854b05cd34ce8948d33223a1e428bfc76524da41a43b287731a5a17a48fc926d1a7a13f48c1893117e615bc8bf526d8f761aec3aa526b9542287c1978a72a4a31aec1ae925089eb13d455452659542497c52c51f98ee61d943dd926b24ca317471791f8a4cb49ac3b287bb0ee63174932526b8eca42563dd9094a4cf499c5c952699512394451b526793d230224adc95b1f8949960128cb49217242c54444f5a2b6289c53084f5152548e691c8b07148a1aa455e48f191e243026a6c3571a99498e5548cd515553b562018ed486270c4c4435261864a0cb4519525f864a31ea32ec1c50cb9382e7058a7691e315bc4788abca4bb0a6c11b403f807e010418e420d841a1dea8a6d14d19a9476e55591db194d43fe57690ff15e1375e6eb8b20a4b7072432b52598cb6003c32b4e458d1e3912723c3991c8d495e3a48d92a4330d5c6b94031859e0c9401882cf07ba0c9490c52558e8a1bdc296525390b60c32928c1c717de493e11c8235052e08120cec19d0dc13ce64708f38a49b0d746b9524b8dea2a6a924ca391f5229ba923c1d311d949166ca8df4a48747d457e40318062364a920c93119d948b63f187e70f82209c06382e705d60ce40d95215873248525c3c6fd170d35460778d50a1a30b84868520980364822846c61100093ea6348908c9e0b1cac78243af8a7a3ea214ac3af0529441e3c29106806300e4018442f869a10ba868c2d121a110561aa84149f17189c7c54b2b869a2caa15ec09505793ee60a08fb89ec307747b049e58d122792029c2e100a5077e32181de8b931a2c2e44fe9891e3fa238bc63f0e2d32061678c80a32b197c8ca511b85a2446a4afc1fd12bd45561b491549a4b105c916412387f2048a5cdc34d173523562ff88d48ebb155c692445388a61d7291dc093012a10820efc70f03be19aa90bc70d16854846052913e9a5b1d946964eaf87ae33b475790aaa18f2c348638691149d36c61318db09abf357c4b3505387ae414a905ca3114d613d4559516185ce46d44264fff8f4a1d52696cfbb241615943b58bf109021d6c2b3832301c23ffc1a8835d0ede0bfc8758d2d1a6a24cc64d8f67213b260c5414d2d95262a1c54b8a6d146e0f740ee86911a593ffe7dd875b0ed63ffc1ab876f22c13ffe905856701c23eec3ad8bf10ed61dbc1918fff15362c2c5588a69164243ec5178a83240e37a27ffcef5213e3ffc875909d1a6a409449992171305482e908832324160d541ad835f247647fc2b3856501c2120478391f7214200943858a6d146e07743488cf0a47f2dc468a523b9f76487a905d23b241542766df8a6f213a48f66598f66a4771dac3dd442f838e453c2178238a47348e434b868f149148e65608691147548de5418d13149948d653b8d131481412e8258af08ebf1ed43af5233838e453a918c573151d48be669865499d71a440ee832d19d6325a916d221065e2852915c0e9120144565588b21163247cc88a8908a4531ea43aa52278ede2722912c6330c5604f4911c15d0091488619283291435487e3d58754a43b47bc7cb521b8dea42b2788cf110ae62892788c5731e2148663a68286a42f326c64052158676032c2c1c583050d484e1928efc973b03845ce52119f761d6a06ec0b7026a0372907ca4f1ece28d2906ca9f0aee286a905cfbb0ea9414e8298ad29f771d947dd520981da255a903c38317094816569907520a5480e5538a9114be2c0c5668aeb144a0f5c27a52019c723e428ffc025152547f63d78c5ca1ff2bac57b8a4114ee2ddc5524dc79b8e43fa8afc6bb1be93eee7dd8b0b160e1dbc7a54fbb8ed63eea897c327067e285a7ddd1c9225e1aec7dd90931f76472489786bb0ede457a8fdc15f1ead47e68fb90931dda47d430b51f7a2ce2c6a8fac6f51bea297a8f9cb190e162c828f8cafd0e162c0a8f5c29b0e693eee7dd800f0ab244bc7dd91cf801e0a247ba512ba2562c0a8cad0eb0e0e2c528bbc00f051245da86bc08907f608044764fbb8ed63eec8e4912f0d7241be5628ad71f8315dc5174fbb8ede472489786bb0d721a147dd8ff521d641bc5eb8fc10dca473c54a506fa1d63f048f890eb23d63f065878a4914fe41bc8ca4fbba39244bc35d86b906a2435c46881c912ae03b48f9835117ae425c7dd8fc105f147ce3b791c9225e1ae48f991f1239244bc35c876f23e647ae37291eb15a147ce5698ac10ade2bc28f8c6e5157d264e88b8992a3df216468951ed99660c3a595cfe1165547ae2b78aeea3d30074078510fa21e2a2a8f3ccaf0cdd47961e884f4a3c72a8452a8c9f1435478658391df955a29fc6898a48a3bb2c145558a7d1a26291a8edcaef02f628a28ecc1c721b5102e045840aa3af42945564b8f883610741408147171d35d66ba8a76a3ab29dc7058a72a3a7070c8a751d1955a0e0c53251cf9a2e) (ReplayFast.packedGroup 6 0x10a2111c97317422d2405a80eb088e183c6f0851f04463eca5b5c6f716d54c4e5428b0d03ba2842988c1c900d14c3e0fa8b96a61b2acc7c68a308cb32144458833b15b23ad436c80cb150a1d2c16882ed153a068c3b98ae90ae62bdc7d18a4f035a2c0c35c8945164216ac32c8554968b12142438b448ddb1bb45738af50b422b5a985cc531172253417682d50f820e5c3f145838732160a984c6b50ead3b362408ecca5571ad49555307a51a44aa1e5c41b083a0ab41e5530598ce2cec1fd8b80a6071b8480f5301891e182c2b252ff8ed2407a97ec1b903da08d297dcd3b03ea3b3a05fc34305aa02fa97cc5130a3e18ca97ad2f525ef11dc4dc52f581b2018c5638a310ab63d0c2be8af68ac303641a880f905f60be432981430ac1482e1ad8dda8b6f0d5c1af85b706ba482a2dbc5b715d1482e5358a85059e2acc5188ad90ee62a741c186d9109a2d3c64080e1189e482a2dbcbcb06ae2a141af83230eaa29ac1678ad91462032c55985b715ee1ebc59083990b5608325d5cdb91756373271ac399056e38d420d52f3882e0b846e652f199360a1a02bc76b00ae003c2ac84f4a5df0f745e088d68293052c0a4830aa5db33bc52b52eb912a407a974c32f14594b9e16886d8a5cb1bc437987e6a5c728e41a58a1aa5c307ec646875306314b7e1e88325060d4b7651286e3145549969328a72a42b44cc96d47a18f4241528c9d21515d92e1e37e9193170d4b6e5658aa114b23e3450f52d983ba087296bcb1316321a3482b4d5f82260de2686c1c71abe453a139c27304b10f4e1c182d107a609046868e2ca5ab07d480252d384c60dca968ca9507a229f2878d0f114f14b0608988190dc638f2958c6a50d4e28ea638c44d162e4b0457e444d98e21134525469f8dc62afa34dc69b162e2bf434f8ac08d374ac434d8ac2a59f2a3c53b83d115494ac634c92b0a59b2bb43468af0a5972dc47d44385870a2d7264ec38919394b2635a89a4a58f2bb43498ab8a56f4adc55e869f15f14b168da890c8d031adc34052b9a5722af43528b06810b02140758566a5872d8c3a84b6193ae2d844e952c18d42292295fcafd15d62894521907f12362a9a5b3ca8f14322d9c54352bd9602308c526512d960231bc5854f1da25a3c7450a4bd197a21d4295dc4a70465093612686e0a5731a343498ac0904b20945a152b78d121a4c55d52b58d1a1a9455e52b3837e195a917cfd10cf5145628a922ea5631a9455d469b8d362bfa957cb190d322c0292ec1f320091a060f9868082f305e420e4e63956229345808a9b1cc629a2764c339142523c61cc88f092b7256c764925c9de72ab47798ab0a55b3bd4492892b10a21f6c95690ec93eb27d454952ad87320b924d2c72713494aae0fa83571d9e34ea954ca89152e1aa451b52a78a2a115428c52a58caa407a951ca971bce29fa950c7a5203d4a7e64d925e99af335c3c4529d95620f74541529b94d233f455852998a36147c33d529785360a5c33e42a1853a0a8433e52958c421d52949ca2b252315dc5605279a4f22b4a947cac10e122afa946cee11605128e251862ca3834704515528b8f761d52944c51913d22e0433e5287854e1cca020c041008619fa69fcd3f00d14a1624b8564a507297c1678a78a5032b6493fcac70aee28c293ec67f0cf60a94399527b8d6a07cc33f52798e122b4277dcefb15ed47fe1ee8da08a3319fc764867a8a2b146428a867aa3ef19f428e867ea3cf143c31944f589ea34b62fd87731a59453675a8cb1931a28ba04fc6f5013e2922595cb0b16422c645588a4d15062c4c5958cb11f514286167903d83ba36827e0c1dd0e1636821facfc115890b0616083f490d7019c4354eb5859e3ad24c6c98d14553dae372913897c31a3c189497f92fe1072595d0eb17c123c61678325041913d63b584f48b373a8c56044f58ede40f427a859b0ee634b430285e9214100b60168a908b371dbc81e87730ede34b42f484f50eca166c91b88f08b3713d43b2876f0ee634b4304860506aa45349048f6b1656499c2b1875b0b36003c22b50a19ac61ae41aa835b06be47dc8ff90a1004a00f4385914b146e29b4257893303ba1a4424091e6a29b0d546b948f1a4723fd48658933195e42a4862898311e22b3c8a68ad0a4ef25e44dd89ff16bd49d64b889b513ee2d7a0e8c1d11b9d49b65348a83059e29a45418a2f24930ca464f523786be35ca91ac1dd14714876590920f196636e290aca8f246a2a92907ca9b246e2ac2902cad123f32bbc2b98a28a2e32bb4520869722e1469e8d38dfb0aee288a8d3cdfb15711f7607787dc9ab7253c0788d5aa2ff287c56b8a5921ff0e645c24dfb9bae2ad42b98a1c9baf15bc86f4b57859e485227ac77323f213d45ab90ff1bae2a7477c8b0d15662c6c5428a4f243a28c26ebc4f523f22d5c3b98d2d0bd234cc499893919361f6c8f08dfb0e1649b48d386f50eca375a5abc4f523f21dcc8bf84f523f21dcc69685e91a6624cc64d91e1240a2d5a257c4b1095e13b429b4b57a3f21dcc69685e91a6613d449c87db16ae37ee5768aa922b629147cb8a2696af1dcc8fc84f51a5a17a46998933193624d467a8caf0e162d5c91c876f215237ec8ee8e45110e492415b8481139a331490751e1a3c22a5a939c6e323b949b65438a371522027c5365205a25238ba8bfc76505fd))) (q (q (ReplayFast.packedGroup 6 0x1836580869d1499182e305860d09221a042d14dbf8ab2156c23980d900d13386556936314de0b5c6708a9f155a3e848528ab10ec61d845558ab322aa1c246df8da1167a26840e98aa9172e28e2852cce1153e2ab47d090a5166a2cf43a889a1154e2aa43428a3919de2a846318491172e15c47f98565054a1f7c55250a58eee0da46708a9f155a243c6df8bf315661dac3b48aa3155636f42cf91571e6a4292670caad19c22acc3b08769233533865568fa119c236fc9b1ca870ee21d9c8cd4dbf9b7e2ab44f189a312ba24345de8cbb15561d8c3b78ab117ea2a8a6d1c7051b454d862ff87a2a6bf15ec552535d9b6e33fc7b34ff989321e6c00e8ff89b5f36bc0b0535b827601225fbcbf70c55494e0709252a6b334545b8833497034b5402081f516762e040b4831ca6af183430585a2a6ab00dc01c8a1113394d4e35a8df4a6a31af4597534f94e24d362bb8a16a6972a145378e051df2372498c53498d72358c23b8e2f00b612cc3148f34a68f291c1ab8a7ca68b1cec21053438812168a9a0cc0323c54cfe2bb8a88a67b0d6c5e650c7a18e2c6a99dc08d08254ce61a882f8a66f12443598b491bc33784257469f8d3e2aea1d2c2e905ca04bc13783a4866b0cd40ee809aa66b106438e85050cdd32e63a482d305aa1f2465c87f30e3e19aa999c74b0e8e1a5464b87870a05487619e82869f2708a43c14ec18f661e0a04cc1dd0f1636844998749013100fe3c58e391c2100661688f92802f358c35c8ec10ea9005600c8017002a00fa843c3dd064a0b3c2c14ec18ea618942584d9b8a6a355a2d1c017210d0e561ca921d0f7627c483c4395872a0d744c74395872a1eec4bd45938ee22c4a1cac395161612d635a928a872b2c0431b8a8314d22ac41928af5145e366c1b48ec103c2078c3b982cf064a2c841ee8a0b138e2614573931f01063bf445c8db5170a22ac056854301ca0e541cb88190fe61f9c08885a3096a164a94dc27904653b065588a8315ea2c841ee929b193624cc0418c0b1d822b9a90ecb0b16562bd43b8921d0ede4c7a998c55d09e2156a6cdca8314d20b3c6cd427184e2023c11748ef91de2a6c16b8a82a65f158c0b58518a65b4a6428c816b0ad14cae37a8ae6a653124465689370a2649f27a2ce131e8a19fa698c03d0965010659d849503ea1ac48fb92d51e6601046988f310fb94c9e315863317ef04f402445018f6a36521d7cbf70ea1002600480a5075e02a428084c0a64b156c2ae84790bc54c8e03185e2a64317b477b4387923e2ef46dc4385870e0e1298fcb210bda2b9a227caa114e6287c56c8a8b089e2b2298ec77114514c5e2b98a72a62b15cc56b530da34e2b2a88ec77115dd38165378e0515053be677c915522394a7e53a83dd1545455e55885ab15413e0e8aa8de69eef4c644998c9b061e0c448ab40eb81d63e0c2b34ed389061e6c0458f4699e70b3c6794e21964247cc3c4470d83ba121c386866e9bcb1c1c3b48b1289bf1dec26f81251eed36d65cc83dd253e24ca6cdcb2115ea28bc5418a6915622a6c06d8f909b27156c2ae84f108fa00742288de50efb03c40b5856480874c5c3be80428f1f29c4164ca17044715f453b40db90f22ef443e8c9b1b7233fc93840439b6a010c98b87a50eb60d5c3d7878f0446012c1918bcb0f6215642ad87651b3625cc228849708fa019403380db1c4217a43078089059208cc0e987670ec63f9c77a9107126624e464d87db261a364c18483e5150d25ce2b4856502d625ca6cdc2211da6366c23e4ed380ca019c06d801b039d36d60218db508f211c4769855b0cae07140dd806924c703544a74ed39b1e240a3c7c0430eb60d5c98b878f1b6a11dc241877d0ab63ecc7a34a05a1d64c64499893919361f6c5024db58086156432e890299e70e0c7698c768f1f010c5e5875b06ae4c5c3d283230f5e1ec498a85690ace12042f487630ece498c7f3878f01ea34cc4998939195e1f6c98e91550f4236d452f8cf314c94c7654b8a9112122a4a6dac78f1a6624e43ed893310a23bd48aa87a11b6a2a9c6798aaca61b4c3453b4a059dea281298dc16b1e8d4c56070804317961d6c1ab8323262e1ebc3d887a50ec61d9c931cef524c643ac98a93199a6a44743c55315926624e464d87db140b2814938930d94a2285c5378f9114d9498e5598af714d62a1454e8ef9190221649864a0594ba2a945028a769e8341d45568a6524be29fa502c3dd24bd010e98b80430efa15623c7ca31144e28945158a1922aa33ca3c0c57d1579010e35a93170ea61afc35d8483262a1e3c02189030f02448a021d3170f4a1ec435f87530d6a120c07680ef008615943d7855b01b228144b38d21a24601a2502c46d001e1d9c01f860f18960234690404388a21e6c021808d18961d9c208478f8d7e1ad424186bb262a03b43c785651a7201942ee8a048f1f1aec35f87650d6a120c98a80ef262e1d4c34287af0f621e942f4860f011a1e3c3be855a9cfb15f452e4db5867639f266ac57d15111e3e076804b01b60194031847d0592007c3b381cf045e074c3b18db5206243ac9318cd50f1e289a66accd521f23d023c7d15b15da2984549878f1c723e3298bcb650eaa1d6435d86b506ba0d5c22393150907120c2b3531592e63ece045816b201d25ce7a380f10ab600742ee847c888f15747fc80b5003a) (ReplayFast.packedGroup 6 0x49ac7c384f5128a296422787851bf63fae5b287a508c13efe0f78b969f0f1d9c98586bb1f7e19fc709927b0ec63e1a7dfcfeb0d76125c65e849100963efc1ab83230086195c0e381a3128a469c5508a5915160e0c90a8c5b18bd3fae35d8657044235ca7c3c5651fd6452225ec4bd1f0d4e5e2bb8a20a72b15dc50a536da6da2b229c9cadf0a7a2b3a9c8cab70a7a2ad29c7cadd0a7a2b329c6ca3f0a7a28f29c5ca1f0a7a28829c4ce4915d925ce2b2856912e605ac7a3855ca70f443c56c538586c21d629c1cacd151628f45678a5900322a829c0cab7144215dc564444f95422b2c5458383089d4dfe55183d7151902ee05d894ea6fb2a741688a6aa6f729f45558aef01062b8228fc6b309222d2428f85e0a34b277c4cf807c9e1715a43648bdd1e162c043d78bed21ee170c2ea8f2b21fb15648088d389e17289457e8b0313922a9c1a282b70ace17a43b88a9121fa0e248d2841a827b3d5c032813d1e1504165f988ab0ef616441c0810506fd3d467a88a32a6f337d451b537784524cea440c3d7191638e4440486986f621a42ca527d8d5e49f25aac4f716a94dce11086568bcf1e947174515913214542f3859c9bc337842b244af8d7232b42488f6d0a2612ba671c6a919c5315e62b8a9499231aec6484b7196e22db27c9c1c91f254dae2f68c9281a7034c4a7533b87763b02728c6a91ca14c2e3d88bfc97d71ed45f54c178d520d1415b838907ae305c3ea5257887210fc14c82c699c739446718cec91531ae469f4869915221a276dc581158d24fe05e8edb05cd035606a8763164103565188a9d071e195c0d180d5149e1d545978ac705a20b8419f82e510a6301401284e38f6a2c6c43b8ab281ab2a7490c8a850caa195c23c8471034607140dd8069129e03542ad859f0bbe2c84019832914610ba619c81ad0d1618dc46c8c530ca224fc17484e308ba1d2c985518d90fa249415a8e8f23194926045933a9b4b1c946d252098aee2b2a5fdc39917f5464e1a98c6891370adc34e82168983125c94c85648823022c046841088c311840218ad888c315240c9c6bf0b6e3522057c63708ba11840158caf0a7a31ac38589090e9a3a143c48193126222ac054858f015e13fc3e4889b0dc6130289ec5ed26d64cac57150d795823a8c5624ec59a92012a74bc6e315b904261ee8bbd169e1e2c4b587050e16074c0848aec9c4304dc0344c7596f2156c7979262923b0b3c92448259c422c2a386cb0d15662a145278d13153913367d5843c856704ec0c3421f8d5a081c3548caf23262bdc74b821f06b631541598a77099a074c18e8319085a3f8417b82f90382194c88b84931b961592266c6ad06b648245768af71d2e44f433784810e1a070432990d7129e115c48e8565099a183a386cebb18ea4122159caed15ee1aa4657881705c2192c64d883513e626cc0ee870d192e1d2476282af0566288c02283330436227441281b49d8b2bb4762833314453b160ee8835043a0114511421fa3262bdc74b86ad15da1aa41038caf193620d455282b7043e29dc7ac832d24ae325a10fcaa518ba0d44511821f03463b1417b51938d5a1aa441a8ec3154a464c53b8c5d06a2288c02283451932074c3cb8318a327081c6578c9b0602464c3b890a8a65f1c7c1f3878aa2a71dbc3fa86e09cef190473b4fbf9f8a02244ad4eb7811e08ca6ddd1531639330e2d181f91c2e1c9c154473f83f2373c33e4627892a187e2b285fd0bc1093e033824f19f60dfa2f0c569265e1592075c0b50c3e1abc3588da908fe2de403381c90e7e1dbc3b8865b08e2189c06b8cc301d60bec1b2811d0bc1189e4a782510c4d2de67a18fbe8e7f02d430f86af1b521ac403381c90cb6003c238873f0b86275472e82fb05fa1dd41b2827517ba0c540d0879e8e7f019c05a8da901ae155c4a78627033e092439f8497059a2cce2d189538c02159c3bec15d0c591cfe2b286830bfe4522313c1a103f619dc3be85688c3f02d46778da90a7711fc273c6570caa072423c806888ff03642eb855a83ff373c8a48b790e6507365188709145102d6222847b0e7e15a42b285e902d64dcc2fd85fd0bfe02d42d180f126e23e1434287050e4e4a1c115832316661d444868bbd039a15e43c48ad8839b340451840b588f64ddc35b803d0e7e15942b4816b003a03b400d9373016a2bfc5168ad50ae62bcc0e68eb703fe264c1dd836483ff1e0c4c987b306c9073629d861f095902d623d93770d6e1cfc2b480ed1bb21a1400e80b500361d444868bbd03fe15a4076803d0aca05ac00e80b500364dcc4c982fd06ca321c0e6806704ee11fc25685110a6e189431385a309a2187c21d8783054e4c0a0ffc03d0aca15a40b593730bd2264c1b282ef13aa0eec1d383b712a63f7434181ff047a023437084e708a612b24a9c9531b754dde39f9375a65a15929b9c6af26e34a6428c536f8e7e15a42b2816b1fba19ec34186b703e61f7c6d4473f892211ee23d8a2d0e7e2b529b1d36315b94db62f68acaa6d72c0c57585ed15b94da639293678e4e168a9b2c67d23ee1cca9b1c69915c54c1e31c9306a3371c2458b4fd39fc23f4a690c3591bb63d746904f83921a2ef44a98fe690b32acc54287630ee22c8454e8ddf10b23e0a8aacad50b562b92852c7df0ad9391e3d988c708711a0658e8cd7163d154662c85511c8d)) (q (ReplayFast.packedGroup 6 0x24cc64d8cc506211cce248861e8bc31e143998b1714961a4458485e1016a42cc82c47338bc22b543c2868520b20da44c089c3162e281c3998b090e161a3c561891d0ec61dbc58e8ae522aa14f46dd8c1114ce2034168838f124a24a46288cd7128e1d3454085f5079e190432183531ee20c6c3e280e10fd924766088b09162218fc58b870b20b2299c84282d10eca2b9429e874d1c4624cc2f48c2919da2abc6078c3f1a7d1cce2f087850d0a41641b487330cfe19ec59d81d303e61c145408b4b126624c464d8bf306222f6c070880d229215b2406c7630ede2c748aa90e08e6717843428733184e4dba399c491162e2c44384865f040e178456a87850d0a41644c089c3184e12544d2865701422a040d181c705ae0f945a58a67126624c44288c9b1db22194455891d210a1d94572853d1bee191c3e2880d105a1ccc073831103a6079c13f93648e6717dc0868c328bc32c5c96f8ac30d52292c3478b090d361e1434290590bc226945409375162e2c443849059169624cc64d83e50f0a125c24a8733200a074c6f38bdb13da299a399cbdb0e663cc4044905905ae299c8428765245e159c30785c324c6363c5bc522f81c20c2c4f6c3291459269658b8ac30d52292c3478b090d361a1463389ed0082147494345e18d0a1a3c58486a91496309c3b78ae50ec62c744d285e10ad2159c24a8fd10c02059c0b68af301764ab406b8a811d72299a2f0c5e11fba48ba2f0c08b0bc23c5a96fc685165e4b7a08ac11501754b7e96f8b110ec64062978c35325f54b7e58b86850dc62cbc57f5059962e2a643b3877120b127b658486850d5227b433f4623859a143c6a342c18ba63d0c310862305814ab634786a916120104525526f8ec24bfa1e5c3450795036e18080daa12f0c949784f7796ca4ab271ac3011eed1e863d08a928fab48e43ea4d51867238d2679c32519e52fee8d7926e97131a549ac494f86762fea08dc2d125bd035e06b894e822f045c4a74115822a253a076c0ed129d02de05b894e814302844a7401d803a046a00dc01b023503c600d80f08fab29145138abd160e1f5455449e993d217fc3ca8c5d088927a64f4847b1712113a63cca3b068a31e24f4d09713d2354418d49e9881227a284bc8d1212d4fce51f85ab1479455e8ab8aa2a7e328ac50d8a131c5a28629f7cacf27db15e45134231837608bc11886bd00954fae290816f0c594fa659e87510d2a29229f3cb2123e64a743c5531f8a66123c2554c1f8bae156c09c8c1e904b4c7c41253e58ee203529f1c6bb165d42ee3c4897721754f8671d85548cb319644924fc1947e3f0456f529da53a2c827b1d3a114a12d5e4be89bf14062c6458d8a65145629fc7b18aad16ae2b4a9efca7b148a2aa45f38a92a7bb2a8c29e8aa0a7b7249441a8c98a7b3175c63a53d787a23d329eac9cd143628e41998a6ea7a72c645788a9714562ab489b8f4d15c54f460e081a0a79f2b5c5648a8b143e2a847a68acaa79b2c1c5498adf148a289c5548aed056e220293dcae3147e2ba45108a8d1546305c55b5017a02e2b3a907c43f279a10e2659cb0b241e32cc93d49b19362312c4a751a789f219ba0f5c1bb03d540368d38a1481ab03545354c0f838a303a7f9cff320194f3614c8fb4a797038424153c9960e077419283990b4a1dec492848319364f1e0708a109e7318fc4828f38a78b1dbc5714547859e18dc193868b0a8d080e0cd8202a78714f456953c18ed61ea457185a515e14bc6978896aa77f1dc44e453bd8ee2407a610cc2105c94eee37593b98ee22c3a6c8c287073236422f0c4950bc14ede62c8e6f210d4ed600f84951e8947de35984911b46318a7e5d28923ee4a647e553b39fbe0fec33f93711f970c5c7e553b18cee23b29d7c16d25114eb6359851ea757010c9d151778eb6358c8bb84f52753003c22353a78ee63eea8bbc4f522ee1d6a784caed1e122bda9d2cd5d230e221a9d1c7550eb60d7c3dd4b6596ca285c528833b14dd4e8652a83dd14d5147e28f8c62985f11446175053955a2c6c8298a9680c310fc21b815f00c14e7e24a867aa73b1b94570539b8e1647fa04cc65f14aa28cc5358f0f07ba02629ccc35f1b3d3ae61f28eb8a71715dc514530b8e4e407a97cc08b030218047ab527b9bd22c2a731ce63163149ae3d7901e97ef04f497c851317ed47ee8fd813ca44321ec74452158aee435a8fcca590aee295a8f2c3990db20b4499f4ec9a3ca286c7648a14a3cb479419f833b1471479652a83451465469e6fa8a18827b3d5c09e8048a28748345504ea99d522bd27c3cab1145e2a0c5348af515ae479454d4f3394ee2904577908f15e13a668318497191d38963d58ba49ab728a48a18a269a4b2b4c51e8ad1159e3714539444f9bf64c3211bc237089e007c00e8d49091a0d5c2b2856902d6356a227c0430d76251474c80430d7625148d342379ae608dc35d9372846f010c7c384f526161aec4a28767046e3b142278ef515da49bc5658adb109a14f4453863f1d1908de1ab8d49009608dc7e282991f023ccc4a74a058d76309a227c6bb1f0e3b143b3844f0086251450291a696cb34949108a54940b3e1c762844f26161aec4a2876300862d943d28ef91fd613d46a483231dea28148fc918101c224e42b387db0bd24154712857327153b16928835d1d89113e35d80432616) (ReplayFast.packedGroup 6 0x130e690812306a62f7c62580ef01da168c249846d09851f5e2e9855a87f718842ad429d87f20fec2d14273874e0a541a683f318d20c640b1837f053a067c13987d682c733fc0b1801a99ff02e40b1801c8833106438e8e3699ab3b3c18c4bd586560b3c4694bb78e3a2eda5d5c3dd24392d9e2fb83e10f1924a61cc8e5492171ebc4f848598aaa38ec4a741af86aa1d7a00aca97002a06bc3568a910dc62a5442c87631535216654b801517aa06ba142c9f109221ed46f09399007909d66b184af06be00f20d7c0150a3e28640d7933f151506be00a81af19de0a1451b8e9d150e2a5c00a81af0d5a242c5478945143234a4529833b153609d462c8925106a35441e78e7506c22a2495480451932074c3138cd506410a160d78237050a2162485c015035e1ab450c857d165e2a22142cd2914a62a6c00a81af0d5a3a745438275050906be74e8a871a52294c13a80151a621ad46e78a9b035e0a1691492ab153a29b45d58cff125906be74e8d291b9e2a6c0998d3114a62a4450c8a87067609d400a8959133e2a3c9798925125224ac42888cb0fb62d9c6d3828512163e8c5368ef51eee0f6c6be81af152e37744618dc29b9f010c698cd291dde28dc5488d311256373c74e8a871a52294c13a8c59153534c6698924b152d34c60748a191d3a2a1c00a8a9710ee2a2435989451a613a768428763152e2a5474e90590029421600a90d320b31ab45f88cb5207b1ab45974e1783461512694d03d002a385c694503d802a34a454d8eed1ee31ab429d4eeb87b605cc20f4d299a52016c00a9337196934a600a8987196a005473a8d290eb1380e8b98f430eea06f497d4bd58d5a3baa13ac01504ea2a2c5ea8e03152e167c7b88a9b0dea2a442ac86ad1e5e33bc23c84c10c3e188c66a895325123ff64af83209ee300545ea8e17952e1ebc44a8f709c072f5413a8a8b0b3e25644ef899f14da385c3d787a90f6a2a6c54e8a871ffa294c70190869ffb2f5400a8275151611fc7fe86ad09cd3ff65ea8d291c2d388e5eb855908fe058427686229c2f005444a8a91152e421400a88951dd92f565ea8a8f0ed62a342d292de97ab09d4545801517aa2a243598d31275628da698c015040e168601e933684eb152413a86110b4240f48ae4275802a2a3c69886b304e9373e7118a969a531ebc8694cd5802a03b407781fb0cfa3f747fe45618f6a27c213ac945153616ac54681398922448200acf31002a2a2c27a8a8d02721ae413a85ab0b422a6c4a28a8e84eb00545458a19246215845438a19152e3cc409c86b9152648a454e870b04ea03e45368ef926320cbc4998c9b195e22ec5e58a3691771a4430dcb6d0e92325a13ac561150e3cc409c86b924522a745498a970e16286400a8a8b12b2277c52980cb0676358c4a2827515360d5c0998c59146e335c4a3820d124a24ac34882b707be1d2465787db167e1bf437d88bf0cd1158679881390d722fc400a8f3e882b416454e42759e622a5c50c8a9314a625ec3d787a9245e04cc54d4139951234a400acf310c3600540be8355237900567988e1d1512335451b8a8704ea294c19c8859082a1ebc54d8133078a3cc4870861b152e2864223847908e2120c311926901de005432b92b303463d0c43b855b106602f43e940158ede1d4c32982cb1e862de42ad81390c5a17f400a84531c2e373c37042cb84a209f40d08297059509d679888590c360d449a4856116f2019c0e482890c46321417d8471090609d42ab80d701de06849ad81f70c5a17f445d50e190b210543d78ffc882b10548708a9c882b2164798861b0eaa38bc3ac8c5d19aa2a1c20a8ffd088e11e423886530906307c0349269062a4bee12881a0a5bf1d8454d52ad88e249a242cc859196949a6076848290b33874798461b9e62186c70e8cb48c372a5c66a8a3724d22a1c15b8a6d065a186c549869103ba3cc49a48a891432011464c8831177a2e2c7d48a950ed221643859318a4d3186c5eb8f310c360d6c8decd631969186e7988e1d196a2a4c66a8a3714da2a5c52990e1153a32b45438a190e160c9c77a869103ba3cc44ac89df133e1ed47178a89008a1d5422392f922ea11c424180f1151a03840508a1113c2216c42f8c9b034a39dc6028b6f12661f146d0821d0cde452c5e9861a995b1c2c65650e18ed21d847fe4cd5952e46f41ae8a5300862a6c1af81331e621aec3aa90e11dea28641918a93245e1dac3d48a8d151e169461081a30a8a3352917ca8714da2a7477c870b170a1e2a8decd731e61438690c8f30a167120c2ae50859c462a6a82cc769152940f63b28a8c9e633bb47988a9a9ee3388c5484f318ec6422a711c763237934a66948a8a9bcf2a2c698ca891a5315dc50c4cc58d76195a619c6b91289105620b876518662a3c3d785d50eb21d5471785590b8611e43c1813f082a18be166808b0a2218ba619ca8d15262a5c51b8691056e1c2c20b8c33126a33d43a292690a421ae423b8d30995b0ce416783dd207930ce2f690ba985330b401e8b5f93e232b435984911bc218942b249e58dfe27945af49ed8e260f7c3c549a58bd2158c6f88788923b1ac498289fc9123195c27381c901b2156c2ef8f750ee9203644891848bc32c5c2f08b1f0ec22c743f6c7691a5117863429059162e178434d8b23089a1244631930f172e1c1454081d31696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb646b18a5685b3285416c87d78aee296239fca6106c2294452a873f14650b665198a5114c20d8452a926105b21cfe52f875914ca2ddc53587a51e01020e8f6808285b329840ee8a1513ae25444cc8d6314ae1a5c02284470906038453282b7193220c46028b4f1ec221fc187830d1dd60f6416d82d9168917963c28f630bca29843c58933122218ce50a8a550af2296407b8a5f14a2235c35592ec8bcb1a543c5829992662444839409994c228cc3c28a650d220262102c573145505be3728399082e0b845688ae1148e27fc4dd82991caa0ce46a882b70d222494493891f12560ebc4e4883519ea2ef43ed8b11194e05bc0a585e5232a427c3a289ed19ae1f6487c86fb0a4217a42f687ef15de2284319862d0a5a126c10245e595a20a64523833907321a441d78b11027a4812160c6fd24ed0a6e62c8d99053316ac9ce8ae2840b1ed43d7820506c2153c3ad42058c4215941028f43185e196c0d186e5145221dc52342058c42159c2b287b51d921ebc0338063040a03b424a84510ee6111c2f2427d837e08be1e287f4840b48640df87712146074c7ec82b7043a1b940228a28839f12040258f1701da2d9413881cf16422acc5638a6b16362c3462c868f045e249458a8caf199d073e0b180e1040a073c534420581c208143b8822f002a29547878e18840b12041028a5714ca3d8c5318be114c109c63568e751fa24a5c1b081f3038a08ca102c79b011a492410282711df241d465686bb04fa071475b837e84fb45b494d4271a30224cc4c18c9b18f508be3b88015078a3be486880330476068c370827d0a3a3f748f541cf96324a7454182cf0616326c49993e70f1632ec5858705162609347e8408f811e0a640e786210ba6175c2b38565042634142ae41cf811e0a643d785590ab6073c228847d00ca3af488b848317da3f4411792c9203d08be04782990f5e04f483487af277a3a720e7c08f0ab602f42ac87e505321ebc3da813d0aca15a431a85fd0c02019403185a31e8e11f400f81cf045e1d6c1ab8f23196241a41388b011632424c371859284e33bcc1388a4313922bf415b87710e7e0052138c6eb0dea2c3c3b89166845f012c3a982c103e208bc138829b26051cfe1688ef307060f5c19d82e718b6106a160c73f0d890a6616085650ad2180459982991e8e1f5a599c2c10aca18042fe85a30eaa1d640be83570d8a10ac2ea873fa6163e1231ac9dd1d7a4462215c5590ab63cac31a90110c450b063ac83230eaa023c6b382c102fa0d5c72c86c51e56125c33b8f570b46158c19083cf080643f42cf85d51cc6486c78542c18eb21d54047813d05821d7469c8ed300ca404427686b502c210ac3c193bd05e300545fb906885831d643aa808f027a111c8b9855913721ad424b8673092a174c7a185d51d7a0d84268911725f2159c2d182c1049a1dd2047c13d011e1d543ac8e2318ba0d742e98f430baa1b1414c8d39092a19dc2ae80d705e6428c70142998aca15a4300824f9e8e47a423e855c811f11fc025808f0aca15a42fe86010c423fdc2d1855b1e8e0d4407c824f0d8a07f411590850d05093e0f88fc3053208bc0e181b900d211b4076408f8f5e2f5c09e808f01f21d6c5e58323049e0bc42cf873f0ee249aa39fd007002a3be417f8cb305ae3bcc7cd8efc85e31564769855a849f023c3ad8627092e093c2ac855b08fa0bcc06b84ed0e7e2cca127c62717961d6c07c87af08fe2f5c09e85c50c42174c7a1856708fa058c2ae82f105e6035c7a4840f049e1fd61658774811f1ebc23f804b027a1d4c6618ff70aba45cc2ac85671e86058c0478e590fea1b1494284950cee168c87180d70806380a3fad123237207c40f69098811f45cc2e987f508fe159c0b18f430f5e04f43a98bd700963d240458089081e438c36284990386007c102822f203e1cd404786e0a1c73d0c3d7813d092a19dc06b824f1c05330e3d78bd7027a34e422880670ba613b42ad917501ae433c2fe86010ac6126493386b5030a4ef46614f0b9e16290a661c40d19861dd2867c47f17ae159c911862ca0b3251c72a93f322ae3a9c53a4ceb9fea32b64c1917921d6460449986e5193632bc5558b0519d6291a5fbcdf51e45026652a8a6114a2498404c454f827a1ab42a7877116563fd481289830dca291c5828cad1555153e00a82ff212637d4867854e8817102c00a47a9a30624cc64d830d06160f7491a9070884f1b943b88a7c88170bfc6fa8a61013229420c0c5b10fcd04f63d4926f24521ae409e85ff0aca479c7ab413d827a49bc71292290d721ea43ac8895084e06042ff87a30aca159c28e9058827b1da493792290d721ea444a85ff0eda04f4205873117ed04f62ff926f24521ae43d48e590aca04f428793268e1f1c3c90b50e180d23d0c31584ed0ab1327e0d682e119b6229c3719383109a327c5145085854e438a82cd1e90931102e3d1840b23f500665568a4900322c1a622c76913910b3662282cc9eef0d147324eefa1de29c221cd12f142a0ccc52842c7830210e421e83b7058d3b3e51080cb15913a768b380150f0a47d48494c678d6a319a739cdf514a920364068b7a9cb31804739497f87c225fa71bce590ef537762cf8dcf8ab615647698483263615926e1c351088d36163b980149a6316c46c24ba397462c9a694c3170d0533fe2fe86010b45) (q (ReplayFast.packedGroup 6 0x27247b68577251d072e5f98e5481931e1443590eb01923b7c5f88efb044228ac1428dd481931ddc875878510d6105c0648f0d0eaa1eec614853b011d03261108a2b06760e6420b8b0f0e361e14501897d137e43ac32f886b0eb6072c103835714fe41d48438287212e032442883b103ce20bc97241cb882e088443590eb0eb6073c3b987850eee1d543dd82e10e0a0d842a78cbd03f6072a110c70918ce2c4c875878505220884523900b0e6d0886435829101f221ac3848def15de0a445f58edf0f0a07341a2822124f2319c58989ff12f226ec388871314fa42f47068c9b1c0621ec43c8bf3177a3a3c37d90f5058217dc0728ae11ece3612701c86b0e1237bc577829117d63b7c53e87130e22319c5898785039a42f41a282b71dd62cfc15a8e029c1b0d1415b887d231a3bac5a14291844249e43848def15de1e140e68c6716261c443898f0d1c1a16ac5708773002a46a41488edf203e1ed45fe916485230b4419d86d918a621ec1484e0d844249e43c281cd1e1a032c3848c67162621ac706833f1c263b7c89c83990dea24941068ee111621d2c73485549c271c246f78aef18ce43ac3da92ea9c1b088493c8785039a032c3848def15de319c58990eb148e38347098edf0f6a027439b4e13819627fc4bc89bb210e4aac53e4e0d8e12291c6338b1313fe25e44dd835f268e421c76f47378dea4a32110c86b0e1237bc577875b17e23b7c3c2822103990a4639d86fb0dfa4d1459f817324ed08863848c67162643ac435870513921ce439b8e1319de3acc2408cbd0cae4a3c22c82210346291c43b8045052137be3c281cd1bde15cc93c4e038df649da6f7c785039a319c80f90eb207a3752682c35b0eb5319e38490eb0f0a21ac38287651a0a3b7c6f789451df607347018c6710d643ac4a2803d266e1e140e68dd51df5380e3c2937b217a24e43ed8f972756291a6f7d2790f0a21ac87589451df61c1449b856f251d341643587b10ea921ae682886b21d61acc356808f10d643ac701870914561acc94787851bdd380e43590eb1a0a1ab43598e03011e2bba701c86b21d61acc7274def8afa3bea6eac57d251d35de571870915c1359e2bb8abe9a0b21ac93c90eb0d663414689d38b157d3416435927921d61acc3849292998722145154c7b955a2aac3838aa8985f15f45104b338d3e2b02435c86b16652e8e74b8ae090d71d844354b778f4a3172599cb1b162a23a435686e3251921ae8ac886a91d34654586486b90d623a441f8f4b232a04f45bf87071c9a2af43838abe84e309c41a88a6491d328ac4358ac121d62c6c09e88858afa2bc2435c6b9203d20fe5858b190e0e2c4a3fad1f316151fa64a286b915f21d8c81747e594fe29f46678a7a8f2b1ab49da4719871e3ad2318ca7715ee3bec5a545838b160de2156c5fd0b4509161dd920f05ed00fe19c82ad07be1c6c01f4209834a06a419c8369140625f44df82090b5e16c470687e3097e20f41228197126224e447487db0dba1c641f08e66832f2d9c3f78719032d0826501897d137e06b457e81a903460ce41b486cb18b2249448f892b195e24445de88850fb62d9c2c18b3f041208446bb8751197e2c5a2c1c4bd0b2a163c08885f51bdd153e5878afd0c72417c0be8aad128a17543d786850eb21d9c1ab8559002a292422c86308a8b2fcc46741cf839e1dac138ca2b002a073c09e8af10ae62b4c170877706462b8c9e985a506ae00cc85681a30a8a378a0e7c01505a20b845568a0312fa26fc515832316360f5c6fa82870b060d5c64d8a7f1e8203cc06d8c7683971ddc0e581cf1e5e458a0e5c5670ad2146c2a7847708e211e4241804b0d5a22549d781cb0ab6498c03487950f762fb42d1910d04e1072e35692950bc61eec03193570f32195c92e81ca8a9f159c2ac89b909ae4a5443585e289af1ab435c8446839f073c2ae89b913ba445a0e7c0e10b3e11c407681cf215e1aec16c86ad0d0a2d9423b877718b20e64492892b193632bc3ed84d70a9e1b948ed44d794fe3d045248ae3027a4f2485441cf88e203b44bd8b6508f2135c23b8777039e1eec39f876d27a51cfe3729090839f11c423b859f027a3d0c2eb9295039e159236bc2fb039220fc17c466d81a2001c90846338e2217d468045e58bca15ae48183c10ad517962ac855b1436036423c847712ce01a454f87830392496c17b87530b022aba2b5c90303920bf448181c90aae196a25bc49116921abc99642db94ae15ec52e42d994660b6453382db14c21a545288a1514aa4984839890d177a295453384b70bd21b5c5cc8a6a896f299c48a8b6f121a2d3c2f280e114aa344c529869503ba12dc18487490ad619b22f2ca551a26294c0ee830f096f1db49d042db85b2299c5288a5524c228cc4eb895113321cfc3f285e514d218cc487890d12322fcc4558bbd0fb61fd45358f631ef237545cc8b67184a017c3d385e90ace0384185830f0e960b6c0ec87e91686206c5ae87c5022216bc25b85948feb29445198a5524c20b6453387e50bca29a431989190fb61db45298ba321d91b5e2ff86d68bcb1d8416c8a67146629ac2f287631e191f9650a82d914ce218448c8a55146603dc2bc8a5f14b21604976473f94b60b645338a150afe297409c858114ad0b661b082d9142a261c52b873f1cea023c73e473f930e47e216cc3610e7e) (ReplayFast.packedGroup 6 0x2a0a0e5c4f50ee6072c00a416f802e05bc0f3c6b917de195c32a81c908ea11ac7ae82cb00d105be00b816f002e15140e5c7e913e105be06a8771002a05bc0cbcef50b3105be35c87e91761005e08a86b901aa00f40ce8ec91c5e1eec0e5816f032e195c3b88913002e00548b3813322a61c146fa890514a9065e3b8909282df045471787bb0c22067401e86b9093603540f382ff09ea409c0b78985138e282c5268ae716322b5c5588a2f16262c2c15b853d01961a443748203195e08248be87170b5a16a424087e30962065c2908cf684072c64526869115620adc50589c7040508264588caf0aaa3b348be416f9d9205bc5248a2b22ce2b4c5718aad161e2c1c01f80cb0a7a16ac1cc829b0c7e083449282d510a208244a7416f8dca2aac0b78b04833b00f40ce840b05fe13d2205c0d5033a079c35c811501f200f417f840d08162cac6758ae2881b2cac6758ad288172cac9ea853d0b5632b45248a2b20ea29fc583878b03ba24cc95288b11936116418780f50aa90bfe35c932884bb2b842d58ad084af1eec717419d8d722fbc35c80f9104206720e5c53508ea12ca0cec771022a1ae432b8655039207040ce8475007a072c12b86e122a6143425842578a3a144c258419d89ea03542298771002a06740e586e10e0a0a9415388ed27aa32cc77c9319055224cc49889390712386464d8bf30fb6405c8f090592389072e00a84f501aa08ec11e825711da4f546598ef905520e2412e91e115a62b8c0e5885a855328e45378aa91dce38c212ec38904ba29149f9870b1c31097615b8d1d23164d2a00bc0170ac9067639a819c822b1d9c08a420391f624cc3a287d913da065c270873c830b1a444998caf0e2e383a08ac115002a30cc01241158d72195c35c8d590ece1ae492d87630382097445483c301a643a499c8185128a103401e86b91bc212bc24782030e5a0aa42d18f170229035606a82ff126e387486443c589de12b217fcac701aa169a165c0d321d109f61ad87ba849f15942b4816b049d04862a388e081ab2c6c62b818716fe2c0c3b18b2104fa1ed4559812114d60e64527833908160adc1e282cb0346066c3b8937d05fe03547d3875319f10f1658186ad27c90b2e0c38771081609f43da8b7f1606061c32b86ad0ec60bfc09083c526fa00543a98b21156629ac1cc8a4f0672196456386a905963d0c2ad893f1462214c6298045180a21ec64c89c51c590486205827d0f6a061c5bf8b030ec619640e086570cb61ab43a98faf05ee04fc09084790aae1dc45bc82ff04a24f440fb862311aa433a090c01f02421dc47c7440b84fa2dfc581840b18ae4bd429d8b790ea6072436b84e38cb611c406b440b830e2dfc5818763164209f43da8ab314d6293c19c8659158e28c4205865b0346138c4198b390a8b1dc400a440b9462061c3b88659158e15445278659158e09f43da8ab314d60ce40c38b7f16061d8c354847101aa1ab4934840a84fb2dfc5818c57112a2c340c38763164219645278759064609f454288e903ba2f5c97c8a6b088e0b3c241877101c23d1c00a830d0ab60e3c2a2885a84fb1d548ba8759112a1d8c0be8dc318ba1dc472c847124d210ac13e8f4291d32254474818698af19649404beb837a06825bfc1870ec63fb232cc659126f41a43b181868cb31ae43aa93ad0f5e1ed45908ab3030e387427a8ad915d216ac32c88e98ee20bfa32cc6b901f229ac51883990cb23162410c4911e891fa63da8024895317543c185c30ab204fc254816080331d5435c86b3002a006419188210fd100665718afd14ca4f0c00c482191d21c2c410890491d34f74474490587ae33b46fa893914661f6c73248e9954e28e452a8637035a0b449a048218ec623a49ee882091d30e0c80d4821954e28e452a82d1193d1cde7998aec887f1ed45fe4187962a2c6c7f1843f1fea1ebc3b38e2f112a061c62e804b24a22f5c86341878e6e2b6421f8ff50f5e38bc2ea8187117a170c2ac84790f0604fc3178160830f1cdc21f8ff50f5e1d5435d8a4f0ece225458a8b1b030e431a21fc73715ee28c46d98ad916362c5470e8fe2830f28c4535833f0f622c3456c8755117a2a147d488e111ce151c4308b03262638bc9e584d682031ec41ad83bb086e10fc0af8101030d1cde39b854921911cde84f8b21128a3f9c35c927e8e371d9459045a1a73a2b9a2a8c57715b1153e2be8a40860f0adc1e882d7060e326c43e8ddf1f2e2bd2148c71b0a9e1c1449b85a1027a154414887370dca28ba39bc6e51d511c6e0f385a105223fc42a845a18a9e079c4358705128a3ffc5188efb1fce3db46d945519452079c58a813d15de153c14887050aa22c4c37a857d15f63db455f455183ce154458a454f83ce0a44474854f107e15464358ffe8a9f16842a7829103ce1db4474454f85221c1c51481e711d204f45bf871b0afa2afc4358d170a9e208461680f918ad153e148870714521c6c00a81e711d21dac09e854f16fe31ec2be8abf15c20cec2a88f4d148e3e8c968471b83ce0a44474886b243d16867a582908a9f2dfc6e085a50e0e2b7a160cc590dca3702148c1e710d628ac58d813d15e23ffc2b98ad30afa2b0470e901e844314f448241e78442032458c8a2b21d61e1443589451df615cc2be927915824eac2d041cfa402322a064c0c924f2088451590eb0e0a))) (q (ReplayFast.packedGroup 6 0x1dec2cf855b04b916ce1a187691451102637284090a8f0d0c51544098dca25f44df876b15c6314c5c6844917e60e3c3bd85b125ca13942248865071e0b4420485a71171102632386f30a8d0c5e20384091d323f3418b879e8a8f219473f86d30a8d169e2c58543031a446a2ccc3431441162657185518dca1da457045479bfa0de2291c52303963112293c26d1fb60a32291c1cb00aa419a1c3c38700aa2fcc1c7852315d2395456c4523870e2fcc3bb813d0aa10e1e02a838685ab4a649d741cb80aa2fcc0e5921901aa1dac09e82d515e222cc57142d583962fcc1c78055243203543bd813d0ed6149a0e5cc5303961d6c1918522839701545f9838f0d761ab406a82d50ef604f40e593c10a4f1b943b48dc08397072c170897a8397314c1c782d100aa48dc06a8a0106460b9c05e813d0ed62fcc3bb877b0b3e156c376405580aa072c3da875906be37d20e5c1cb18a62ab437a8aa70a4e0c8c6b98df48a4f0b845c681a30cae1aec739409d85c210e451a8329142501565f9838f00aa192c37a89c915e22ee49e2407780ee044a02acbf3071e1dec2cf805518a60b4404e8aeb000a1aec32b81a31c3d027604e87770f0a001427fc6bb2745119e6f18a2a813b2fcc1c78bb9244e2b7202acbf309fe015404e8e4115e21b94790409d80aa13fc5658bf3071e1dbc861405588ce13fc27a8055013a2fa4566409d9aaa015623384ff09ea027437a8c530a4e1ed4168838f0eae1ad451580551491027623387b509fe13d46298527013a0b843af86b52485149e1c782d106460d7c5c682e70b4e068c0658cbf1449119e27f81cb155a1b9423344ff83962fcc3bb84ff22ae2dea27fcbf30b1213fc629838f0a8e149c191835f171a068c2d38cbf0b31169e1c782d105ce2e34170899b198e4422293c4ff0a8e1ed41c7809d0b321bd456993c312fa26fc293459997e6395456645478f6a314c564838f05a22884767805505ce28fc191930889ff072c6298bf3071e0b4427f854715922b7455185890f6a288438c805514ea353451f45898eee15463768b7a8a8f13fc0e58bf3071e0b841b4854715422b343c287770ef6435421f86ec8a8f2fcc1c78e5489ff13fc4ba8acf136e2b7c9c985278dd61bfc380844910ca314c1c782d11bee253431d864d1bfa44fc3e68e2689ff0b4437a863711724f0c57144538eb6156c1918d6483972fcc62c886507ae1f2c09384e5230a0b44796844918a60e3c0e58027014a1fac3f387e310522114402881508a6144c37a84ff18be0cec0688f1b0a9a044c03b8267117113fe0c684ff0365144e56986d9145513fe62c812707ae0b841b4820722ce1b94716858510f201dc3898bbd0226162444b445397e63164272886507ae1f2c09382d11e5a11241c78c53230a39bc0e5c2e705d60ce419d8029031a28ac3f586f5039511266298bf3071e0b4422489eb08a6281c27f89e318b2167c50186f513ee156c05e82e705d60ce40d18cc513a513fe2298a0717e6280c28989db1406114c5038c5317e60e3c37a89f709fe2e340d1865724b21aec4f78df51772283c09e89f28a3b274c37a8d7313ed144e1c7817d13e62ee43728ecb13dd13fe19489ce89bf1bd450144b1817a0bac0d1925888a73aac2cf84530686273a229c44913d6314c2d9444997e62dec62985ab13de110c50384490196273a224c38f05a20b9c4e7854909ea0cfc38c89d32556276a221c579139d10364fb891d13f50a36326828c881716c41d743c588d227742ae43878ed60e1c38d42d58ed6472416a80d4870f1dac29342ff8af22b6216ac6bb23910b2e06a8a4f06822c7a14dc5570dad09165a48ba102d603c2104c5590aba26e401e80d700d212341e24205891613fc282858e840718f416e88a6839720a40d941ab947e296c0298a8c820f09ec09f8068801b04540068d3d09fa15cc6584101870e1002006cc290c22003408a849b01aa13d47798d3d020206ac0e58789126624c449a8caf17e622ac67a8203130a271c5058a4d16022b9c585860d225a0adc0f387450dee1be427c852d1142228c3f78b5d0b5a041c05442039d1e1bec37a89f715ba2be4521897120fe4e3c2d586910dfa1d145aa858e839723943fa41ab9a7a3bcc27a8ae3163216ac58c80d51dee00549dd8afc8203045469e80d5001a3bcc27a8101137e25f45018a4915fa28ac5718b19160e1c041a285f70bea16ac37f81e70fde1f8c0e587870355079e2e4871f07be34aa0e5c177073a38da080c5e9022a040474881151a7a035400684f50e161bd456e85ab03573bcc70c93bd0029040608a800d1616040400a877113f104065808b69222900365eb811501aa341434286b309ea040469e84fd0dda05bc0e586cb001a081427a841705c21bd44fb8add15f2290c4da8971271e1c2c66b8789070224cc49890e9116232bc5f988ab017a205c37d85910b1e1bf42aa84df088637f2006c985149a2c0458c8ae716161fd4412853d0c6e24cc49888db116232bc3a680af11564af489688170aaa16442c786f70356112427f80a70019072e08a8101203d05be89e84fc82030d6c3d881010776091417b82b301123ed208ac01703ce005c0e5816f007a0bfc08a816f002e082456b8ae71616358c29e83550405082600b8e2f0f6a05bc6cc92050dca08145784203949a2c645348b13211e) (q (ReplayFast.packedGroup 6 0x25c2c540b1940601ac036804f00de0134028819d19121a4404a80970162162e47d8745052203f63858769141d02c6035806d009e01bc0268051033a32245018691016220d42a689e705c2081c4e7833f0afa27cc09e80fd141e1b941cc870b13fe24142db40b194061bd44fb86b91c6602c2258c399247502c650186f513ee1ae4035806d009e01bc0268051033a32243488095012e12c44198835016223ec4ef87450ee20a422a6c06b00da013c037804d00a20674644809501220c9c96c43e78eda283a182c103139d0b2e3729276843311a42ac419d833a013c028806b00da01bc026821924ea013c037805100da013403592770dc6280a10cc2cb0346067410c89e707ce281c3568a0305221aa418284b1975a3bc21f3c21913ce1aac16581a305d6169a10cc49105961abc0d182190a3e281a10cca030d5e1a9c04a80910cfe19ec0e9870504320c169158e608597013c037805100da0134035819d24ee0c141658a0a860b0c144eb87610ece283c02989de860b06741f38a07060a0bec17e832306b60e044f1923b10fe33d42c58a02860b0f9c5038207017a273c01e830506b62f5c3ad84b10d66279a182c19d1406162c48087db11f620d440880950122024c4f18345020648ec8b48381190a276c1ee8305141e087409e854c8b17013c037805100da013403592770522398437186850b1512be2b5878287cf0bac3a7804f00de0144036804d00d6024404984af017a0f9c4f380eb24ea1fc448b8813139e040c0708ba0895f12bc34286a10b17195c4fb44af833a12bc50582fd07020eec4f18c43247512be027806f00a201b4026806b24ee0b2e3728a02833b0b2c2d9819d1a0a281c17f8a070e66102217fcb4d13e5067616589e3033a281c1a382ff13ee280c719858a833b1d8c505806f00da01ac028804d009e280c326819d040e12bc336c4b113cd12be01e84ae8a9b1a7435489f7095e279a0cec5b30596081c09e8a03175a153434e86a913ee279c9a4819c8a9b280c4f187631416153432cd23b071216da2d9c763141601bc036806b00a201340278a030b66193637a92748b6716cc16586568b6f1dc44ef45b393ae068c50185b3140e081c3b4877101aa37d44ef45b38682162e353858b1341169e3a8858b97663bc22a6c2cb012a024443e887f106a33d47308bd9043912c64f984a18afa273a230c0ef1fb910264f383e78b02273a165c2cb009e0144035806d00de013493a82ff8ec6137c50542cb85961abc3568a070d0a0bfc4eb834113ce281c04a80910af627cc2b285690c023f743a88683122a074c7eb42ff8d5a03aa165c4810d5e279c3568685140e0b2c175c34b139d0b2e5038091012e39e448a8c0511263bc472f84a085732f4c15c42c59462035417f8b1e85171a6458d4079824e0d0403c426781ae156a0ebc81703ae31b4283848a8327064c2d885af0fd5064e3bd839d0dfe1faa0c3c2c500d105460348f43183503560a880d5032603540a8846116422c6c9f1861682a324dc0c380d50d7605420ddc6550cae11e40dd81c527b201a20c3c26705161ebc5908187163603541658bcb0dea4f9458142cb84ce0a2c3d78b211636035435d86168517099c06a87550d76023a133d0c9163603549d580430d763fba0a8c5b70eb5049e2048077163601dc2918b17137e28ac02981270af205420c0ca210afe2b6a0a8cbf3071e1dec27280b104da00a42248c5305a20d0c6be857f0b81049e0588bf304da0e3c3bd84e5005211242d3818081ff03b405d40b180ee0e3c6298c5f0a46151c58b4077889221946298bf3071e0b443bd86e50dfa139403b8549016216c40938c5f05d6009c3e787eb100e211407f866c824f02c44328bf3071e102437286fd0ef6139422485b100521fac422828b0b1620a403b859f18a60b4445c828d040e014c1658e1a816301dc2a48bf3071e10243bd84e50dfa112462982e101620f9c0148127040e0d040128d7b0c221702093c0b107ce2fcc37a838f0ef61bf43728865024d02c65f985230dea0e3c3bd859f00ee152462982d115ca2bfc2588f3c80ef2fcc224852302a226042048ad5170e20f440a8deb163e16cc1c7877b10ca314c168805301620bac2a680c700ee22e4133837482a316cc5f984090dea1bf41c786e50ef621941f3864d15b2014c093c0b1024e446c145818d1c7a2102058c02917e61bd41c7877b09ca1bf4372844910ca0b443e787eb0a4e206c4148845117206cc14580b102a119361f3802917e61bd41c7877b09ca1bf4372844910ca314c1688deb170e1fac40a883d10520a2c03b82e7068206cc0038151831a451203bcbf31bd60e3c3bd886505a2153406388b90226054403b43e797e60e3c204877b09ca1bf4372844910ca314c16882e118be0bac19183410686009c0988f510f9e1fac3f3881b100e2114336854d018e22e403b83cf04ce272c84d8d3b13162c32133c3e707d2099c6af4077a30a1f2c03b82668b672fcc1c7852308121dec27286fd0dca11244328c5305a2161c72a85b122aa2b644b289ab0f9e1fac3f38807108a014c2d38c5f05d60d0c33645a797e60e3c3bd85b109ca112443282d10b4e16ca145c38f05a20dd488d828b0b0918f619e863b8686286a2d9c52711711026291825d0fda2c5a12ecc53071e0b445f984090b660b9c05e876b0ed2) (ReplayFast.packedGroup 6 0x2332027c0b113a60244503804d06ba275c1ab89db059e273c191819913c60e64258887d10f621445f982e70db202f44f588cf0ab501360488a070162274c037806d00d60144026804f033a1d6c02186bb012a282a0cec19d13e627ac175856f13cd0bae0488a07016235244e9419d833a0244503806b00da013c037804d00a202c44e987af1416280c6b9864c833b02443ac8a068333066450580b113a60244503835f1406024450380b10a39066605889d30122281c07ec35f1799025626f92748123013c028806b00da01bc026809524ea024434c8a02812f17643c14091812a06643a8890d169e025c04887671392282a048c04f00a201ac036806f009a025493a9277033a074c04889db0332277c04d8a0f0ec212ea04bc1990ea224345a7819d03a602444ed87710ed2277c04d8a0e812b0664037806d00d60144026804f14060bac644868d012a27fc59e891519ea03f47304095940601ac036804f00de013402882eb19121a340ce81d3012a025c38388df0ff10bae501819d03a602444ed81990162274c0f981ef2016275c16782eb13ce1a943a8890d169e0c34070857b13e61f7c2b342eb99de110c4f54255824e3bf20cec409033a27ec0588b9713a506760cc8095012e06744ef8a030d1a2cf448a8cf50e8a1c2c1f3419d833a282c50181990162274c59e890f024e275c37a8254833b02444ed81990ec2283c1f2830481230bfc0ce89e305d6275c0cc80b113a6024404989cf0af216044f589e71e4e39642d181f1081a277c201832101c2108c43e887b10222fcc08180bd0b86282c46e8c588847275c25887671415103617f819d13c60bac4eb8199070648ec168887d10f6214422482e71a06282a0cec2ff00d601b4027806f009a01440ce80b113a60d4c5c08c89081a06641e783fd060a283a1e2c46913720f120cec0b113a60d4c5a689f3033a103605889d306360c6462580ef03e21f7c84c4305988e280a0cec3fd141e0f3c027805100d601b4037804d24ea0664501819d0ea21bd44868a0b177a32ec25442eb8162274c1a781990122024c4e7857f0af216044f989eb13ce396479385a31daa3f0c0f883cf053a2f3c4f180e122d221f44088103017a156c2e182fb1ea60be212acc1113ed06660cc82fe833b02c44e986990d1a10320ccc19913c60d244e741998812273c05889d3068615e44eb89eb18763482058c0b1140e0bac250806b00da013c037804d00a2067464480b1140e1a540cc8a0b0ea224643ed82550e2a27fc182865913c50c16250806b00da013c037804d00a2067464482550e2a27fc04a80910162281c34a819914161d4448a8c05043a07744ed8305069a275c03c85b6860b273c035806d009e01bc0268051033a322404a80910162281c34a819914161d4448a8c05043a07744ed81d3122e204c2d381a301263dec4ef807913ae0c6418e80e1020602f42114255939e01ac036804f00de0134028819d1912025404880b1140e1a542508751122a301410e81dd13b634042f481d316de169c0d185810aca159c4f38481091a123c077888701da168c4ff825503410666250806b00da013c037804d00a2067464487670ec6277c93b8715060a278c6768bbf03310c16250804f00de0144036804d00d615344eb876324ee02c4503819d19121d9c4ef8b8913b61a54048809317360d3433680bd03463bc441888391716204c64181d3063a0384182466d8776411a2a6c06b00da013c037804d00a2067464480b1140e1a5410382e1033224546028b610942081c2a689f3211a23322a6c0b1140e273c2c0857913ce392c4f541998162281c035806d009e01bc0268051033a066464444a1894219ec50544a18162281c035806d009e01bc0268051033a322434a84a105d61d42250c0b1140e0bac2a689d712321f6c48a8c05141e01ac036804f00de0134028819d191202c45038695012a024410e81d303ba276c3e189e324760e24250454d941e01ac036804f00de0134028819d191202c4503869500f212863b689de816319b44f384a113d602c438c8a0e816302c45058a030a9a278c0ce806b00da013c037804d00a23224348870b1cc223dc5de8d7e8e3304f42b789f28a9b02c450587b1117a276c2a68c5513ad15360ce84a109ea27bc035806d009e01bc0268051191227ac29e80b11416280c1678dc509531d8c4ff44a180d601b4027806f009a01440ce8c890162282c5018691094227cc09e8a0f0e1612a40be876317ae276c93b89d703ba15345be9056895302c450584a113e61ebc0ce813d141e175433684a913ee15642158e2312f603bc24144a18cda12844f3466d8162282c336867b8ec2283a336c2070f0a12a44fb85b39c3a04522c5c5ed219512a6035806d009e01bc0268051033a32240588a0b14061c2c3488e6111ee2ef447d8caf040e18dc6358c9703a6276c25489d71bea2332254c8ed079e1e2a00cc4a9003102c605889d7140601ac036804f00de0134028819d19121a4404a80910b1620d42d9813d17ae283c4f1870b1cc223dc5de878b139e0f3c1ee834513b6491c10e45b38cda162c41a85b3140601ac036804f00de01340288d630c9916ce05889d700d601b4027806f009a01440ce8c8914061a4404a809106460d4410e81dd13b5162e501806b00da013c037804d00a206746448691012a)))) (q (q (ReplayFast.packedGroup 6 0xec4db89910d5a147c0ce4057807622544db4035807626dc44a803b136e1ab402b89c7128a26cc03789af133a00dc3d287b11396268c01a85ed1b6a266202bc06f135e267402b8323007626dc356807113324d5442d8bf318a61d540cc89a30f6a09d44d98215932206762be89a6833331644948ea10b3e3cda039c6e5137501c63bb8057064600e401b835b06ba26fc4c889a3132a00d44e5813d0eda0c1c4cf403580ae0d744ca803b136e26fc1ad89a3056e0c8c01c8035006e0f74187885f180a14a410a406f933a015c1918039006e1dac4e5806f06b601ac3b98e3480df1d944e38057064626649aa885b0a463612035c76f0521015e01d8e75136d00ee037805700761a143aa403b807200ec035863f0c6e26ec4da80710cde1da44e5870b137d01ae74288e701d201c4039806b00e63a14473886100de0664191835726a9066603780570eb101ce037805713323cec03789991d0a239c02b899500e631744ce407380de264443080e9007200d401b8333061a0c3c10d82d7034601ca038c8e710c203a40378057007200d401b8071133232444ca81990436068c62e899d061a0c3c16b8073802a346c4d183dd00e5066602b8bc300dd01c6473886101d201bc02b8039006a1d543ac86bb064626fc4ca935519320d544d1406f938601bc4e589bf0d1a01c44c88103134606643a8833706860d2c2bc899d1332265426189aa83331a3401b803b079e0ff41fb899d0ed2267c19b89bb05ae3d52081c349167901c601d891516de333c204406f80de26744df8199066e2642037c039007626440378995069601c44cc857f0b0215e44d989a71356024468f89b4812b175499d409188fe11dc1448b7880e326441a58695132215e44d58581134e15fc4d980390076347c3a889b5121e24547258f3517e62dbc4e3859f16f60252037c991007200ec03789990686347c4da857f0b0215e44d989a713561af497b84770cba2de2037c06f007200ec2bf85811366269c6088f27136a3f8468f8349134501be1a7831b1f86312c07785a301da124c2bf85650bfa26ca02bc039006e015c4e182eb133201c44df806f136a040c3d689cb0e160c140ce88e716de0c8c43089350f161e241e785e901222654618899f062226745ef8fc3189603bc84c409186962642037c057138602444df80710f6601ba048c091136501c602b89c307ce268c02b89c300e2267419882fe80e3268c02b89c3007200d42218071132a1a544df8c99180a24544d0407185d6266415889b500e2271c0e3877f229d0ac64d18057138600e401d840d1a3d01c64d180571386103403889ab00ae270c4d184230ed60ac44d785ab075e0e243b6899e8847015c3bb87b885ff015c4e18039006e1d4448a890d16de2d3c7af8e848563015c1f389c280e3015c4d1844300e101d66cb8b2707ba267c039c76d139501c602b89c3007600e468f89b505fe24545b78c050846219c175899900ea01cc01a800300e212844ca8695043a086c74282b10e9218fc0da89bb104620a43b48771107a46944e5858507ae0e241b944a19822114e4d384498b022642221c9a3081a270a211c057138600e401d8caf1222108c4da868918d9108e02b89c305fe10361a4899085ff015c4e187510d0a1a4c17f42eb80ae270c17583e78d1a26fa175c2eb1396015c4e183e713460cf43a8891516de3a1431f84098ed226ea1f3c2eb13961eb4081c10313650bae02b89c305d60d0c4c84305807200ec34684e8812b02544cf42ff965e269a175c9bf033b015c4e18199807200ec346870b0ef22cf2081c0570163270c048c57f1321015e4df80911396015c4da80390dea1c2c63589c716de1ec43b38935134633b44cf4093938e1bd44df409180ae26d44df87a500df1bd44e34057807200d4037899500ae266404889cb0ed61e9409e87ab135e271c4d989bf13461694348833927b63162048c05700de265401c803b0f0a02443da87e9137e26cc00a870b0d2219bc5b789350f1217b40494091933226544d18339012226fa04ac6710ee226ea049c773135d024601c803500761c2c348866f01072df464c405780de265401c803b00ae271c3d287b10ece26fc4e589a3133e1c2c3488ce719d9015e0378995007200d401b8057139604f43d589b3137e268c3488991068a15f464c89a710621ae45c58b4f01f23a147af899c80af01bc4ca8039006a00ec02b89b30f6a26fc4d1870b0d2219bc47380e919320d144c840578cbe020c4d784f5132202448e78056812300e401b803b0eb603e4191835b133a268c1ee830f10be326c5b7887d0ce23d942a289ba810700e401b85ed01221d6c07c832306b626744d183dd0105024601c803b0d0a26fc3858ce880df01bc926899880df08dc4e3806f13961aec32f8091135613d44d785ab0126268c5f8835f1366358c2b789a6812708dc4e38037125a48644ce4091846e271c35d80370eb6486491b8323133a4d544d182cf125a216c1cc859f18a6114a037c6bb132208dc4e38035006e1dac91487ab135e26cc4d185a502f649344cc8c59067624944088573020615f44d580bd1eb6269a036cbc5038a240a035c9950f8e0cfc4c84051954a2bc45208f591931013e7918c2d21ad01360488a070162274c049819913c601341ae835713ae273c4ed804f1416010c4f580cb19e6) (q (ReplayFast.packedGroup 6 0x32bc45d8a3f192243fc52d432d8cbe2a8c51f832d15c6224c35948b394ea317452d88b315ce29d46a6884f0ec60a4406a885315462b8c51f88b70fce005245bc8b30ece2b9a459ca751a9a213c06a8ae318ba1b940d5877115c122a61838396914f1e1468c484f827a213a429c8530ed22b844538ae70dca2b8a453c76110a72b8c62a884f14b62ff4717885301aa28fc0be8a75064e229c52d8bfd147e288419f885315be05f453a81dd2702111c24180e10ee228449658ae0909f2b6c5108e2f109d214e3a78852914f0054449c2d707ca3f02436cab70ade2b22429c89515c9213e2be8ab690830c3c41781e4855b0ab47a4483b9a1611e4690467586662db211ec23d0dc219d4436483982c201244ec87b89063231c760415f9e56057c0ae831a84fb39d413e88948f531e1407087a90bd248923efc51b1e91021626081ef03e61f7c04285a29043295460b8a5684a7168c2018f7f102a498c09f825306fd205631a82131ffa1262409c351039234220b6c567172630242b4816d1dfd204647d88f7195e2ef49d2480f81da255a403cfb30905093e2788d39049d1fce385876101a91fc65b88fa88fdf183c807406d8d7a01b23f6c6bd00da3cd23f5c06726451f9e1eb8b251c591f8e55d8aa717ce32a472847d18372436a3e7c75500861d6c3d883608f9b15f453847cb802a0f5c7c893f08f930eec3c185dd1a411a763e4869d132d1f26524868b160d1f1e38292d4857701f442582ba8f8b159c7dc8212885f0d7c6b1804b17fa2e5421792508f3f1e7c55c47c1957229043548af08f3f1a5c576477b9466295c3548a648ef307145e2422788ee13bc1138bc48ebf4c448244407880e4d0a3abc4df06f51cd60f691b88e3f036414480688de3071c35e8bc48a1b0c1c39e44d3a35a29aa219c5c50de2134c286808b0c5618b42198f2a8de317146e3439f85221bc20d4c1a9073e00ba38dcb1114c60cac53e46f3963e2c0c80a8b0c8de3466c58843978de61bc413a4179872e05e238cc19700291c3e35d90d68c372e2c5a7861a80630c941438c9b00611c1e37d8703877a09d236cc30704e91ace3b38014832724cc3a488e2809b01340c94527809a149a34cc04d0e05000e001804d17550616001804d03091a4e001804d195519ee001804d0e1d12f6026800309791976001804d109d1966026800313c9193e001804d212d193602680031b211706001804d276d0e1602683848b6f01345b542e98006013417445a7800601345a2454d809a000c65c45438006013484343cb800601341e543a5809a0e920d8c04d036114a60268b868a3f000c026922c8a3b01346b640318006013401843a3809a0e8a15ec00305791466026800311911426001804d172113a6026800311e5137e001804d1bf90a1e0268003050d12ee001804d116d06460268190896301340018bf48953000c2a140238006008a250c003009a2cc2229c04d117d11260018e9a888701340018e06884701342e0440d80060134407440980061f121f3c0030f910ef600187c08623000c0268b42861f000c02687f2860f013400187ee860b000c02687d080fb000c026807c85ff01343e742eb809a1faa02cc04d00b10ac602687e6850b01345ae4275809a1f8a132c003009a20ea122c04d168d08565198a390a4649020cecf431b7d066689a8a9881ef418c18c40b1a24e2c32049cda526cd01d6691911680e70f946234071809a000c43282d7169636dc1f28f671942234c284880f00fa02b40558845117234dc1bd82651e3d00ee57185ab15a500d62488682800700d414289b50006024a01cc1c90536196a01bc5fd250900d64d380350892270a001c003136600ec4db803700e233bc10a40038006268c03887b30baa1e0c01b80710006268c1de83bf16f100de4da8763033226ea001c00300e626740388035138600ec4db807510c2246407b88d7136a1aac13a40038006218448c80b0800700d44e18073133a000c4e38039006e365c1ee8761139502c60388003138e00d44e18073132215fc4d985d5082e00ec0ce89b68007264401a89c300e6267401d89b7007200dc00189af0ed6272c1ee8d97193624cc5cc85e90b022d244d34003809a00d44e18073133a0cc44c88417000624ec058899926aa0b3c1cc885b10c22fcc62989190ef633246be90730b5e09b43278e3e816301c401a89c300e626442bf89b3082e00ec4db80b100ea218448c819da0e61a142c0855b134e09142488627223101d601a89c300e626741988039006e01d2058c035138601cc4ce8331007200dc2cf8075006a00ec4db885b17e6301c4cf80eb277d01ce03989cb0ed21d844dd89c70dca26fa039c035138601cc4ca8347016226cc4c8819d00e2396401d89b7006a270c2488b491e4e33bc2f485a3136a07f43508df11a0102c601a80b0850b01c401d8cef136d09d667789a6833b16044d34073806a270c039845283331b8c4df407380764c3c4db4071806a270c4d585791321015e2488f6d0d5e1ca433f8fd50a3100d601d89b700ae27c44d3899100e2264401d89b700ae27c44d38035011e01ca038c5771355015e01d89b700e2264402b80738afa26ca038d3ad134d01be359828480af00d44da87af012500d601d89b70d5a00d402b806f13661ebc72c861f137e271c7e5895f0cfa0c847ee807280df) (ReplayFast.packedGroup 6 0x4cda027c8cd010607fc0278a4d16022c6458586870fea06fc0be8bd71506048453441bf919a2c8404181bf21ae07fc027803d149a07145808b1916161a1c31b87f515ea20944998caf1dba325c63584811506074c2b48565174a0d547bd80ef20c2183c288842d1a0e355c81d933883ff013c04188cd03fe126c362808f251507fe0278a4d119a020c5808b0b038a2ac419687f5045e07fc76e422f96422c2c0f38b19056e1a1c3fa8b6f195e24d447d88250fb22d9c3a283070dee1cf20ffc8cd1642020c517804f149a2ac41a28b19056e07141968b0116161a1c3fa8985090215942f48789126a24e467a87db0e8a1be480f86f709f21dc400a90fb110204ac0fcc52d00b22292027c8cd01062c0458c8b0b0d0e1fd40fc8ab103fe126c7d1804f15064a749f38933193632bc92f8b9f18dd07fe0fc8083119a023c84a839483f3020c517835f1a9207ae562808f1191048631b8121192d0716041876f13f106fe041849b1bf2023c27e418f8ee241f20afce750a760d82050c6ad0375021635685b88107020c56b818f07e9020e58c818f158a23345908985010648dc52686a9010a2f5c5f8817d0f6a29a426b86ad22ea2a0c21c8a2f25f211c42418b0b0fea0cb40ee82cf008a038407889e1142202840d2885f193630145b78933043a431433782af0ee2169c88285f70f2502160c7907881072c640c78ac5119a2c84558808315ea1eec3aa88950d0a1aec58587f5149a338c7288a9b1022164a041c8cd1642021435686bb010632cc3b88b2a8107021435d86ad031e020c0ae92ad09ad057623f835116f2203c238828881072ac451780850d7629341a28b19056e1ab458588cd1642020c23f81c116f232140338813070243ec6e48de88107057472c80850d762934466818f15622c645908a6909ae11e432986230106156c0af862d0bd217f461c903f1535020e042818f09ae194c0ae8759156228bc35d8a4d068a2b1402291750d5a1a1446686211e861594240822f149a2c2c5588b190ee2428c8be81d30105057672c80850d761ab40c788cd0ea60d446e1842b0ca6120c7a19093062a428a042c18f15622c644668b210eb61d54042801f02ba39641ab8351149a29a40df85e90c4217f42ad8253187200520dfc75b06a239642b38565062a06fc6e18ff908f2143c9598f4300d23ca47d841bfa50a19f43e28fdd03fe06fc7d8415d810a063c0e2856701e2022c0ae82cd0c5a4acc7a141c58eaa1d6c31085fd0c02373c2d182a103f24f440f58360810b063c3aa875b00960cbc31085fd0c02156c7978c750b46035c88c926309324a5c16a881506c207140428232865f159c1978c1501d90cbe2b284810ace038458c875b06462ac44668b2115064a7419786271e2e445c7e8855b0542174c2d489331936497c29d8a688b5332ec3c58b130e0a454a197c8cd16422c640c78ac516161fd43478d2f19be1e2a0c7c6b9165e233471785b30f762ac435c875b0646192c590898515ae0454103835706ba2a0c94e8a69059e04e419788ad0a7a16b42d488df10f22134134926d0562209c0d9818f1e2904e609c84f4915b1ae43ad88cd022a0d5c1ae8a6916422b5c51780cb0b662ac4197853d11be22b442685551c7649b246fcb21253a2ef49f3878b16161c1463148d5a3ee2c2a2d9d2370b65233646a88cd027a2bd45178e1d262923763b68a9a91ab1da44fc419b83360802467c0f123d2264a466cac5027a41da464c57d15e922fe35693a6819b031c06687029177124c6a148b79692124430493708d430d0435081ad17a122ce277855890db47bc771432d95c60cb456e886d26551c46388831090db0cb456e86e31d0116263b48290865b162455192370d660cb42c48aa30f6a2b6c3d5811510d91ace196858915461ed470e8ab7185e2b6a2c4c32d065e03543d2858915cd0b0609e876905810cbe1978a3f0d662b9c4b48a21068a2b8c15b88b715be1a4438588bf13da1e2c3c488b3180a20d443f88fb167e1d1437e86fb050a008a459ca21065e28fc19684170f0a00f445988b70c522adc0228ae315be1c2c45f878b079e0d1445d869110ee32640d181d306321d4c32b4629802e1ae423b84b30c52156245fc4170d660cbc51f8a21068a2b8c45b88bb15be1c2c34882b715ce25a44998939106a32bc3ed88170dfa1b9459f86fb15c20bac41488bf05c21dc40d548bf95c6192c52d81b506a221dc6b18ab691772b7c3858a3f0d2229d494f81dd1f82064e0c9878a916f1e1445b8ac9065e288408a8577156d22de3568ae3065e1acc5738785082e195c67781a324f61dc49ce48b38d661e1420b87bb0659213e0e386bb06ba08d411c829720160c7c642924e865f0cbc564884f272e2ada197d219109e012c3598ae7065e296c5ca9250865f288453a832f082e4a7c4b482cf0b833d3c2e0484f8d662b9c20b89691442493452d833b109e29d494f82cf0a86193470b8ece909f0d5c6b146b3882e1acc3b38015065a1ebc5718785046e28fc4598ab7109e338c56d48b3846e005c2b58f348d670cb43d78adb15c61e1420b8a5b046e28fc4278893156e394448087db1d121aca449c23710a7387400b484f8ec60a42196c853109e0354459889515be224c11b832c91272b8c42780d510a62a8c573889515be22cc510832f07ba1c2c3c589331936))) (q (q (ReplayFast.packedGroup 6 0x4dcc80241398ee6020c21f80150ede04f406a8291027224c490c9318827315243bb8387204d00362a48083001a04e4196400d8eee020c09e83f90b66152400681151f462d5c2d5845d1b9a1b943b8913888bb020c09e80d50eee15241fc86b9022a16cc7d1800d0b56117429e8b571ac60c8c49288b110a2128426b82cf07ba286c8f180cb27c1135e041813d07f2152408a80d50eee16cc7d1800d0d7216ac22e892510a222c429e8a6f142e032c42c44a1923e2ef449288510f1a1e2c2f4870b16922aa453d8a2707323ad222ecf6308ba247c5de878d0f1617a45a48f0e88bb3734216c77120490fe69df801501061ddc2a4813d01aa00341fc850117ed0fe6041813d277e005406a842d1bea4efc21680830a9204e41968777027a003409983f91ca910b604185490eee04f40068f2287f3249442883f888570b3c1ee921287f33e8c8a6900687eb04f4006cc2d001900ae01580270aa90e5650993d714710dee53287691e310de64f884910aca1e64305432f8e521cac2d18fd51a1d0c9e24b8d290ad90ba637a92be85ab2ab40ecc76920b9020e0ec80830ae628ac3b4916a859b48dc01241d983b2020c2a48dfa855f4efc00a42578d7e31220ecc08303b23c4211fc0d500de452a0ecc7770b66095a041c96d01062d0411f8a5d04ee03545ba81d914ee150c2d98aa483b32d04041854904ee04543bb81d91a9908fe11f82778ed2412a11fcb41010615243bb800d192207663dd81d915ee020c0ffc7ab1c5d07663c285b3010505be6ad86e51acd020e2a4844e8033013c3d780190106105c05781d903fe05bc2ea82338ab2156c0f5cdaf09da18ba0b7c13d01aa00541eb87af02de295c3b18765157e4e440f58abd0c7e302c4988c5d1ddd07ae3d78763157e1b8c44a8aba82df05bc3eb8a1482df1ebc62e87af0eb205bc9a68a7282df0d74191813d0ec61d94196829101aa00541eb82d71696368449989311272326c3ed8b27127a05bc81480e303d615dc56841eb9cfe1ba437390a7082e14f4371874d20fe0654095870282df04f406a80150ec60a445a5893319360d7420b89450d5a477409e80d5064600543b18291169624cc64d8b27127a1d94196893105ae39fc1ae81eb0e9a191c4558865082e1ab437486e702de34920f5c13d0eca0cb406a81eb0d5a25120ffc1d90032013c5158a65158207fc3d785d51c450766057804f03b204f400a80d522be25120ecc083015e013c00c81d9011e43dc00a813d01aa1d8c1488765065a08cc66d82d119da24cc3a6853d1a9d08ce09e80d526a625120ecc083015e00541c182d1009e00643b181d883ff15dc56941d995fa1d94587832d0c72023c56985130a7a300a057c767009d020e0278767009e006404180af03b2023c87b41d98f5e1d641af8323002a2f5c0be8ef5128a1a1409e8765065a1d8c06a86ad03b207ac692934f052204f406a83e5045e12040ff8b0f160e292479c8ac083ff356c0ff8577157908be09e80d50aca15a42f480e119be1e4a0ffcd67027a035431f8ed7230e3c0a0f5c53d15a229cc887938d27261fc456941d98baa373a057c64b011e192c3b18e930ec6470432587630aee2cca041ca1b153e020c0578aa70bca24820b7c13d01aa005426f816f0daa090425085950bee17d42d686d882df04f400a87af06f20dec1c08ef91f263212057c7632225020e3b18aab002a295409e80d522162a9c4a286bb00a628e200cc04f005a22f48fe89450d7e1ebc3ac8765027a03543b38018805b251435c813d01aa1d8c0168767002a0f94804402d921604f44a286b90d7e1ebc3ac8323005a4cf43b190650d0a03540418b0f149229fc5328d1503ba0b3c6154083921604f44a286b90d7e1ebc3ac8323005a4cf43b19065052203540418a4714fa42845314083928a1ae435f802d047e242c4a286b90f5e1d64191933d0ec6419437192830fe229e2016c13d12161ebc3ac8323128a1afc35c868501aa1d9c3b180150522419477c8083005a2c3c8ef8a49247e29fa016cced126600b464d927281072aac5568a6f155228e416b87f0809f07640278ad701062c044668b21163207ac57a806f161613d4412816f03fe1a1c19686ed12662934006908311b602bc611406f80de1eec4f841ff83b230b453481ff15060b3c46681eb15ea013c56b808316022c2c27a88250c6e0cb4499853d0e9907fe7d181d883d707640f58fa303b207ac6168a690a022ac40278ad7119a04e4196853d01062c045908a83253a0b3c19288d50c6e37cc9f341eb809e2b5c46681d902720cb429e8b1901062c04526800d0c1a29a40f58a83064e0b3c0ff8b0b0fea18dc5f241ff950607644668b2113e247dc3da929c83d707649d68301009e0764466800d14d2020c5809083163218345268ad702720cb429e861109362c844c28b0b0fea37d40f588d9129a4af437c86f708ba0334174817d156107ae31b88e111f224c420c85c90f121e2c2fb865d060e0adc450925483b3013c83741bf8e2607646d0404f8106233402781bf0d6a4e8c9d6808e837f013c01e8b5f010607ac517416d86aa00f40df808f02da03bc15981ff0aca08bc1fc8d291fc21c948a4422f81de07fc2b2920b06aa1d6c5d2822b25c2168c0768dcb08da41247ae806904ee2f220ffcfdf12be23b20e2c5650ad205ac46741bf8ac2) (ReplayFast.packedGroup 6 0x5fc10a8019001a29cc113808f0d5a057a113c019001a29cc53f817f130e0d849a48b52842b089c10a837d1505089e53b8a17262e33bc3c7421594ee285c0068a7314121ab459787cc82ff05fc542876907b242720bfc785014205fc35a93ab23a9028600c8a7f16a605fc00c800d014229ca0bfc17f14ee00643bb9007246e49340198a5082ff18441ec8387042a0e5c5418d490d7e30b4528817f0ed6282479a8477044e26f21c3c35f070e1d6a10ac21514e10f660218396875729cc00680190ae629da1cbca73001a006470543878d760d7c5e6900686fb29e42a08a7e8443088456a42ff9ade4b8a179c1e307b20c22177c9190fb624345a783db029210720a5c73b0cf6106c0a5842085970e741d542af921e01dc2588a5a807f00fc00c42a1827a2bb451382a10f4a38bc3c042a1827a2bb4585800d159e15f455e8e2b165d01f603e884a84df3d0c79a41cb921a2d3c5de890f01360754038417f81aa00cc3bb803b07320b840069095039605fc13785e90aca111c6e7845109e213fc23e426f801a00cc01d839901aa072c137893117e6377462c426f806600ec06a8b990f1d08562be8a16839713d450f8a7326da3a920bfc77700661afc9454177953e00cc552811f8afa286a01dc03b05aa2aca01dcaad0eee00345508033154a1e1477987bb1c3a2a7c3aa86bb000a005472d803a8223486409e8d631c5e3e943144033807e00cc09e80d51bea00543b890ae806700fc019877701923bca01fc03f1296047c088813d01aa37d42a2411f827a035401f839900660b843bb811f1f46401c4c68b65059e0f745c2878b0e1625f42e0411f806600fc0474111939200fe019803f01931aec0dd403f80660e6409e80d50c220b840e58df5002a1dcc3598771019205dc01f86e512f2291c19c82b70d221bf437d811f126224d449c8bf3115633d43ed8f6b0e8a329c70885b107c20f7c17f82b124ee206c40f85f509ee05fc4998851195e205c25485971086044208fcb670fb227b43c492770bd2047a01fc033039604f406a8df5002a0b843b9877102ee1acc1cc8a2b12fa29245878ec9007e09bc1508caf04290a860b983e1110509be492893318b2020c2d88396842b214431f8a4912fa156c79a80bd158248e41738887176e12142a64177827a03540648df5002a1dcc359839905c2167c2eb8f4318b2251c66b825f124a247c49583df0bd220d46578bbd0fb6020c0bb8b0f0ace4e941098f5b247105de7ec83990672250c15b86e508421bec13a81771451072e09e80d5160e291408280150ee23d2a082c1cb244100ee3b88cac8067003427a8acf006600ec08241af87ba193a01dc00d154200ec0068ad3001a04f417086e51af2435201dc00d027a035401d870b035e486453941af801a0b843bb83dd22fe1e2a082c00d0eee34f2041cb670fb20c1a019c00d1542003409e80d5159e2b4c38586e51c321514568400d8066020c5eb8105001a06ba051c0a3061504160828a2b001a4a42082c033001a0abc13786ad249a2fbc7a286570392068c04193d5027a03543ad8795006e0bcc17782cb065a14f42d581050ee2005477c821505ae3bf45f98f1b241904163bb87750542159c05d85e9275e0df408289310dca43d2150c8991e2e3f4494482a106fd0b2e356876f189e17ec28a42af80660d4473a800d25260034906854909ea0cb400682af17e61b9478d80150ee2344a157c0330a920d44006924d1d76068c91c8083027a035441988e112621f54385878b19da0f3c00a88ed03a60abc641931c855f00cc2a483511d76068c006923918f2152401983511d76068c43b86e50ee2291a137c00d241a4a4c041813d0a9213d419685ab0066493406a8cad0ee2005478d83891c3224ac38587db27bd08565388a17146a305c5374033801a00cc0d7c777242a26320b7c13d01aa3da46fa82ae827310e404e8a3280671ddc2a48083027a035409c832d0b5606bc0b7843f16ae08540198f6b123e2ef48bc9180806706bc041816f087e2d9435d8139065a16ac09e80d50ee2195c00a8dcd1dea3be40d1803317e63bf452842158eee020c09e81af0a9205bc21f8b571ae6003450286bb02720cb406a86270c3e0e1c32b87050cf2068c10a80931e2e2fb210ac5ab0a923dac10a83f9142d085648f8bbd124a21445b2878b07ba3d8c16791e282df020c0d7816f17d20d8473a416f801a020c0d78139065a04f406a87190ee208542fb85f502de24944998e55204a460413783a113060fac18382cb12fa0e5c58742cb8df60b2a0b7c083001a04f406a8139065a06bc38c8771042a17a42b28481247232bc3f292930a7a4094167816e842b48e486086e51a2506be0d786bb02720cb400680830a9205f4764821522860034949892912561f6c4938cf5124a21441cc86bb0d0a16ac0068083027a035422e877110d61bf42508d51056e0f7c1f086e50e8a108437d8abf145214940bb927689430fe4509445d801a020c09e80d5002a47947448a12842b003410a41af82720cb42d58083027a03540d7875b24320c8c22e8a3314aa299415b90250ee200546e6813307ae367222ec083027a486400680d51bea00543b8903307f315dc7db4215a72a295a09cc0830a9213d4356800d17d204e43b980150ede04f406a865722ce0a446fa900d0346208410a43878d5a)) (q (ReplayFast.packedGroup 6 0x13ac37040858ee602120f9c7651392013a042c76d0109067e0a183cc810b021405741378d3a2bf457c8691148502161ec808504a60d541f98f7b18d209cc9df8d6303e6067c077844708f20ea41bf801b026b04d409b855a83e7094c1aa83d9277e358c04281f31ef635cc1398201011a02243f7844684a74efc3b881f3010a0f6470e877701aa025c82585ed2196169485c893117e6230462c8176810b07cc9df86ad010a1ddc94541f383e64efc1ec86ad01f233bc72c80370c4e187c7e5825312be3ec419092b301d907ce0be8033277e10b41ec835108063d0c63a81c103e60bda201c06710250f663b88767009e00346cc4387804e00a4176433199862b02196c01515310b9606a8b1e825f12fc25c8702814f06b435082e5025e16da051c0a70145001e61282d700e2001c20642f18b4e333a157c1f51b4a0a744fe42a38cd619bc320848a84df1b9c13a42198ec200920c0c28f0cb9053e1f58940812f0cb45728097030101de03b8cd8812f0cb457282f1012d044e1e88383059e243c4868c5310ca2d3c7008c811a220b9c1d88375018e053c08988b9103214fc1f341f399f611e432d82f50abd025e1968ae5084e2b8c04b8ba302532b7457186f509fd025e0948ae3159209bc23b8adf012e2a8c1968ae503e628fc1a3865b012e2a8c1968ae50346072452d8e4b1eb63dcc57380bd121e0e643e941f38d7a1de2094c129169106ae06b8366828f08641334129835617a404b8aa319fe17fc574812915ce051c4868bbd1b561e343c48a8d05464a7a0a3cae3070e0cb4572875113422cf40f9814685471dc4570871515be07f44d283208253025c551832d15ca17fc5748cff035617a45718767151a36ac094893314b6326c48882a314ea0cc468881d3028e1d42151c09715460cb45728fc3147e35bc4d041ab8bd2025c551832d15ca0f3c67f82a30bfe2ba40a381ab14ea0cc41968cd115c906ae04b8aa3065a2b942018a8d1b5624cc4888a2106921d42043c3990c9e0b3c043414795c60cb457286a70d4a1a3451f8ab7172e2b7a04bc147087e06ac574814714b60cb45728ae3012e2b7c59e890f0ec22b9c09388a6812f06ac5748ae3012e1c8c7b785a083570f645738147012e2b8c3728ae10e0a0e1c571832d15ca296c4b48771151a06ac09382af12621d4459e8b4b0d0a2b7c9788a7487b32b8c1968ae514420f64418857915921d8c7de8ba287b30cb457285d507b109167b3889d01c609121d5c28f0a31025e04b8ae284bb1a5438b863f083234546058d5d02b2197204bc50f15ce1d9c04b8147087d025e546850f15ce051c52d80971bea0eaa04bc50f15ce0eac04b835314ea2a342878ae707ca13da04bc207028e296c289850f15ce1ecc12e81870a2a025c53a8ba30a262b8412e832d15ca4b546208adf03a61a3459e8bbb190514562878f6f15cd025e54682d115c20cb45728d7707ca3ac46d08c47012e24cc498838110a2244443282e5166a4b4a289c4ff0a1f1544574939d028e25a4289832d15ca0e1c59e850e8a270abc3b88a8c83e72b7c0f98a3e830f1ecc4638e47086e060c0c3425d865a2b940a38a5b0b3209742898ae9079e0cb45728ae3188e1454287cadf15c60cb42878ae48a2b2b9c1e7814714b618444b4890d055e2ef45a78a8d0f160fcc3898a75059e234c349451395c6097457483cf09ef0cb45728c4715be13dc486850f8ea21a94287936287ef2efc59a425d879e051c52d83fd07ee3394546876114ea0cb4572814714b62b9c12e885b121e0c240e9832d15ca2b8c4d08b3d0ea228fc56f900526c5143e7b68ab68a031bec36c44ff8ec62b9a27bcbbd19763a020a3c14715c5117637f8284828f117437a814715b91176573845d15ba1d8c366445d8f661172250c1c926ed11761dd832d15ca12bc1ec445796922e842ad86011e8d09ce3b88272870f0cb4572845d15c610fc1c38ac90942115a26bcc0104cd12ce17a855a89430cb457283491441117651f834b1441115e55186f510762b7221fc32d15ca166452d44399c520c3a0a3ca21065a2b942c08579156e024456441298872243c0938ae702520da420b937f1edd04a61c1832d15ca0cf421c89190fb61074168890f18a60b9c0948ae31c5a09a4639886506e642ac0c68147014a4b045c7443995c60cb4572833d166a3dcc3a88add15be1a9455b8cef07b108461c182d1067a24cc498893910a2244443287db18e60b9c3a8837321561074134841b042204a41408147014a30d2213cab70b0228821fcc74504da138414243d985e22b221d5c76115d10e5e32183e6870f0cb457282f18af22882162ccef05890b262bc8a16844f2d949e78f87001a1112111c6af092203bc076846b254e115a10ac065183d05fe0b5877c82bf057c0bf8a8282bf29fc0af86a282ff28240afc15f044e2a1410a8a7b02fe28d453f870b05e21dc41118a6f27aa4c647028ef9056e3722111c397059238745388a1717ae088a178c21521390b2610a8a8314fe057c0bf8227150a109c38c4227872e05fc01e813d044e29c435c8477096622cc5d74227827a0b2210ac3971c3a1ddc00c878e82bf285c1d5815f02fe08544c389f106b61ec43d58e1d15060bc453c8771200108560af8a7f042a2d4c0af8a71142e2fa4111421594fe2a0c3d8876314fa1b8c44a8a7882bf) (ReplayFast.packedGroup 6 0x476a02aca5502ee0272026c46706a2013402a8b7703b2013a02aca9f003e01543ad87590d8a17943dd40558ade2a82026ce53007e006c00a874f009a287402a82e500b62ddc02785890e9e006c00a805505ca1dac04b82b71c8a3e6447c405b803600541c4809c80ab1c2c671404d856e006c00a874f1f2e246c1eb8389013a0b9201fcabd003e4e2201cc01f089d00ce08f8a9e803f0064006801f006600e452c8019001a1ddc9268d3c807300cc00c800d003e2594550803f143e006400d8015027a035402a887b10b60e241eb833b083a00e495580a080730cec7b380f30a8500ce00c800d003e006c00a8aa1147a00cc52c813d01aa015443d8e8915a500ce00f8019001a28f400d801515420e2409e80d507ae25943bb82e107ea2ad450f8345008a2b4c37a82b70dfa1aa460b841b10fa21ec41a8bf31932301c37286fb03162b440da876f1052025c2d882ea803f007c064801f0072006c09e80332556367c35a815f1df23bd4191808f0922318c382822e807330b4926808e803f013400f805b007202dc04b405b8126013400f801b002a006409e80d522ce0264519805b00aa10ac0af405b80321ddc09e801b146602dc01f8e5900b5026600d80150032024c09e80d5009a007c0828ec900321b9404f8a628073161c026801f0072026205cc70b164902662c3801b027a007c00c87770131024e05c8093012d02e6026813d01aa006c00a91751bea14ec52a40b7a2ea1d6c8b984790b8a3cbc5ad801b0bf61dbc2194093803e013400d80190eee04f42c3809301334f5404f8774812700643bb813d0036396401c8a5502ee016e356861f12be1dd40498cbc807300643bb813d003611fc5bc80670c4600e43ba404d811e007e00c87770132007c779804d07160d14658404d94560d14524401f816e026400d801500321ddc09e80d5003e261c3ad8ef307ae01343c591810f1a1c142f485650ace410424689930ab23d0c2e9825122a5013600c8777027a035404c801f130e3bcc00d801500b6292457e8b070e02079c31b897d14560e241eb875b0d0a02dc4998931127232bc5f988650fb61bac4e48401083a1dbc09484e50b3e05cc0268147079621140c4871d048e19a41bb848909bd016e1c483d707161bd415b8af9083647c4592401f8172006c00a80b706a2057c16b813d1df2016c04c801901aa28ac4be8a4915fa2ab41c48b5f01b63bf4583841d0f4e2fcc00f817308021c7427283ca8173006c00a80b706a2057c16b809900321ddc09e80d501b63bcc753838a816f02640b78018806700643bb80331e45026600c813d01aa4d2467780330222026204fc13d01aa006c00a808f013e11fc5bc80670c4600e4273828902be1ab424182d71b9e1ea43a9829a807311fc5bc81c91cb20d4473a935b02ba00e412881a10c5a07dc67f409f8036005409e80d5003237d40998a3314ae29548068a650ef6011415b83d7083621f443c8835177a326467681d30e0a32f478740858ed2021404f40af8eb21d541ae8dcf0d76093c223409f813e28041af8761148e09cc524409f8ec204f43b58097009e42bc825804f0b4a013c8c8801b002a0f440278301203e3b142239025173a120a042c769010a02763b0804e810b04f404e8a23027a2ae402283330f3e0214577409d83ba006c00a9033066621b404f86970139027e0ee801b002a0ccc436809d008a02145558ec314c6111c093848310b64f1a04ec01b002a0b5c54f8ec3088e295c241812724a5021614881dd0036005416b905711ce03a4430821b061a068c0708429166e272200fc13d0032027c06a401b815e4efc1ed83cd00363cbc238855d137202144ee876d0ee6007c4b78f491b96183c2d18f4304960eb40e4829f06fd007e00d8471137215744ee87730ece3cbc00f87710112103c04e856717da059c05b409d81121dcc3b3855d0ee2021444c809d016f1fac12c865b05ea0dfa04ec2891e85006e08380850036387421480f1011605ac86e401b8036041c3b88085016e038488b8f171eb615742ad80b900c617442ef81430bae013c3b687ef011a09641bf83cf0826482c91b808501aa1dc40af82910f1624cc64d9025059e027418540b9816e445c9988069108e02dc88b93310ee615740708107010a02e408b86850ca61d9c3b6804f264a04d401982d8826b041c04280d5009e1dc4148815f0f6a440c3ac8cff064615942409025026a1b945828a4703ba33c209acb0f160e29246658886822f1d6c3e7836117e24c9205cc1070ee2010c91b804f264a00cc81240b7820e159c2b4851b1c3a126200dc107003602dc05c8f5b2165006e09a877302c6006c0b38566820f0f640dd843f020e067c3568eb30cae11e448983a906fe045c959872f1c42156a08bc107037610fc0cf83d90d5a195c4898eb308e20ea41bf87670eaa1dcc08b827a87531304207928884f7058c05b856707f64c920cfc771033d041e3b88107033f27240574107887e0f643568eb30cae11e4083827b07520ecc0cf855a887f0f643b88767009e10fc7b889c8887f1d9c3b6804f0ee209f44e4442799de2722201d04b009d06ee9cc84030eda4eb41ec86b5096a06ec047440380860f621edc00d015d0f363b88ad115a61d9c139c6e5009d039e5508a59064a49940bc80a31b4e034440180e6829305241ed8e3684a7))))) (q (q (q (ReplayFast.packedGroup 6 0xcc77a815f008a3fac027800d026616945dc89251256214464d87db012644cc52c8aa1064a0b9c0a480e68127011400d80550f0a3fac00b804f02661dac04b8bb912561f6c4928c9b10a21afc1bc80331dea057c00a8d4906463b945c6803b05ce068c1e8896b1902377c05e81d301c20aac2ae92bb0ad1015600b801f003600540128055003e1afc9d540558066006c77c801f002e024c27a8055044e224c90140938066005c00d815f01aa2d9477c8ef523ed015600d801f002e414c01980d5002a3be477a804509ea025c2f68d3312721f6c3d092db0e1618dc29e8f028067005c00f801b002a01547d18025019200ca02ac0330a9200e2019c04500aa00cc56793ad1bf500ce01980930f3a0cbc2b28567062e1e8c24b849501de03b47e7895f01ee1d4c78240938066024c02a8017008a006c00a8a6115520a841c18a2702f60cec050914118b627d2019c09300aa006c06a803322b6005c530801f0036005482a887d10f62144093804f008600fc70e89f48067007c00b801b002a4aac019804f0f7604cc44a89a9024e21ec1744033a55600f45af8017008a1d943b182911182011406a80970bda00cc06a8045003600543e58e39112d024e02a801700362c1c955809322ce0352049c01b0ed61e742b285670ec2125c077804f0b4609c47d640558132015404980a18086486497f4093808a437c049409980aa0d5c00b865f008a006c00a80d50172296455084f5012e073c50f4055802e007c00d8015004a024c24d865f002e0152049c65f0132024c02780a101b63e8c2cd40db802e024c32f80a10036013c0998045003e41143b580970b4a2ee449587db24364afa050c017003e006c00a92191c3a0154012409380861d840494099802e006c55a8fa321aa1d843b4905a8127006c00a804d803e009400bc017009a0d7404980a10132010c97f40a1817200e2049c04d002e012c35d8bef109d01463b58096809b011400b8467009a013c00b8093003e1cfa026c01701260144022801b002a1d9491c804d02be4f5416b80a1007e021406d93dd155628e46e28aac81b7006c00a82d705220f4472981dd0c362dcc47b8abf1ca22c3a050c01b002a01340af82d727aa024c3b2801700a20a44022801f01aa3be46d093cd03ba394a026c0450eca025c62e87a501aa17b400b8051003600544bb89390fb6013204cc039002f0264616801706a2358a00bc0990126028470e85e7002d02869ea801f0036013c429876b012e4f4c02d905c813302640288af900a2024c81740998142026404b40a1812607ca04cc0930132317407c86852542024c148858700a2336c022801f003603542f690bb126632bc335866903a612045c988ed082205a47634099985a024c04c8a430ff6291a04cc15f00360054049809907a243c455586e3226d02669ea801b002a057c16b809300a22db442f8b6f19b60a4409b8c9681271d8c049801b002a01443ac8c5d06460d743b480d51df20aa43b7805b012d024e00f87690f7501ae00d801502be0b5c11d8c8718fa0dca028c05100d630a401c86ad00361d8c3b0889080d701140358a2b1852378a035c0511852011400f876321221b8c22d869e80a30144035835101261e743ac85650f2e4ec2049c01f217201ae02886ad0036013c00f809301aa026403584010b3e465c3b7904280d7006c00a891f177a01ac69a409981aa006c02280970b4a17b408040938ed6014435a80970126013a028c0f91796013c028876b012e024e16a805b809e01142d293d502be007c00d801527a60e5464e8c0680a3007c9454045803600543a7801f154a026452e80a114822bc40228aed01260b940288277009d014602280a10132007c5788aa514821d3c00d801514ba2bb4049876105c9011602880a100b602641b08301003e29745208aa515e20adc1a2896d0036005432f80db01aa0f5c744887d10f621fc41a885110ca049c67a892f17f642ac0278aeb1c3a1d9455c87c10ec6025c022887715de0a440858c99034a0fe41e988fc81b70144050809906c2007c3ce832f0ed2159c3038315197902663a7809905ca007c3b4876108050326006809c8133006c00a805106a2057c16b801f259e02845208aa515e2016c1a280c90132006c00a82d714820d148fb80e881932bb47ac939a813301441a8815f0132013c3c2801f00362bc4050803d148200545af8ab90ec62bbc31886e312662bac10f88908133006c00a82d7003e02845208aa515e20adc02d834501b6377a028c0991cea007c0508a4100b602646b18ab9008a032406a8aa5068a006c00a8aed0f3e2bc474a809319da29744998835043e03e402840e9a4122ae204cc01f15e22bac064875901321eea064c7590f4a013c00f8276816f1bd402740a1803e028405b80b91a924c3205cc01f0086263a050c01f0172028497f40b98f0a010c06440b7803e02dc027804301721e14064cfeb089d02e61ae801b003e02dc027804317f621345788aa514ba0d5c0af810901a902de00f8b410143016c00f8aa5003600543a782370d76013c1c4875b24322f2c191815f259e46bc52e812710b621ec77e8c7705ca1dac57882c1124a214417380f31901027e093893081331b8c746409381723a2202dc01f144501567648055003e0cc400f801b002a1da43b0804f07124094372852310f6) (q (ReplayFast.packedGroup 6 0xb43858789126615f410f4043802e00341ad874f14020b9201fc019001a005c3d883bb095d00ce00b8d05001900b600b800d06b600b43ad801f093600e4103865f0d8a011406a8a2b002e00345eb8a2312921c2c34b804f007e00ec04b80330f1100e600b800d00864cf40068017142600e4658403f801a00fc6584045802e3b0c0064043802e00345eb801f0a9e005c006802d17ae007c926857d09f900e635d842e806724cc49886fb195e205c022402d802e4cf40064019803e126c227801717ae003600d802d003200e4006813d002e1ed40198bff21a900b601c802d003d00e601c801f0936006c00a808f009a013c0218218809b00e462280330072006c00a801f0936023c3bb80250d6a4e8a01cc033002e006c00a86ad17d200e43d593ab004900e644a803380661dac06a84f5007234b40264039806613d400f849b275200cc3b580d5002e184427a801b0eb64eac1aa8718806700cc01c8dd7003d00e6019801700aa22f43088039003600541668033003e15f46584055803600cc308803901aa057c04b85ed003e126c00b8015088e373c241880709e203848f4847d246e01540278eb91e0d015600d801507ca005c3b18bcd05220c8c91e87928073007c24d80170ed238940af80850ec22c14630804e806700cc00f849b002e1d3c01c8acb15da013417280851c4a057a026c017003600543c2804d117a2e9427e92370fd1013600d801502be0f948d78a5d003e126c00b8a23088e373c19484830aae03846c9830b246e216c42f812716de013c3b19170807304f406a80170f6a006c00a875902fa0d7c0cb4033803e003400c8549005b126c227401f803e00cc016804d0ec200e2026c01703fe00b6019802d022a48dc00b402d8066005c026801b002a00e407e933d005a0092026c017117a00e6027800d1a7900ce00b801f0066035401c806f009a2f5c1ad933d1c3a13f43ad803d0d0a015402d809d11da302404c81d301de3f1c2b28d53206a1dbc046409d80de005c01e8c55053a1094792848f0a2243a42b48d571a0e40ea04cc017267a013c37a89710e1601bc1c5835b0eb61a144768c0903a603bc7e385650bd21e24818893312621dbc6578097102e1bec022408d8c1e0234288819b1aae4122049d33d016d016e00b8039160e013499e804f1c3a3a4202ac017009a00e499e8e1d009e252c06a801b002a057c1f282d7002e013499e8e1d1962013c037805507161c2c0ee83331b41015606a801b002a057c1f282d7002e01341ad875b0d0a4cf45eb8e1d196201bc5248afd03ba19d442f8c9b16de24cc6369187047d0136037804d002e16cc79180d500b60152037c257002d016e00b801b0fd2005202ac0170036491400a404d803600543bb80430032009201cc0170ac227c43d8806e8067005c3d587550d0a27c47178d951d8638940af8769052241940198a4915fa04845324033802e1eac6ca8e2f0ed2137400b8e2502be3b0c00d8ef50f5638bc4f88a0106461da48328cdb05221d543428015192e077447088e717e6218418680e10ad212942ac859f0ec226b4027401f803e1da455f8ac10ec209ca00fc961002e035400f8ab900660d6c99e8ac10eb6013c3428039157a435c3859237147600ec3c48933126232bc40b86fb007e025c022c5a511562fcc00d80150dfa16ec1588bb9095216441b78e7709bd00fe00b835b22ed00ee2f485ed117e025a01cc01701aa00cc00f933d009e2b0413e8ea28067007c00b8a5700661ec401c875b0036005438780048073006c00a8a57002e00cc3d8804f024e24c442d841706464d7472140338036005452b801f002e1d641af8004803f005c00d8015003205f45eb815f1dea295c50e83e50652095200bc017007600e200bc03b003e00fc55680331552005c02186b5009e4eac3b4873e802f00fc00b804505aa013a022c017007e00cc5548aad0f4a22543b49050802f005c01f8a55003600546fa80d4806700ec01f801714aa00cc0af801f0036005432f808502ee013c0218024807f00ec019815f003e00fc32f8085008a010c3dd80ae808b006c00a803302be00fc01d865f010a013201fc03b007e016c02a864b0066005c44a86ad0126025c02287cf009d011600d80150066057c192838307a2005c77a8045024e16949eb8e3710b621ec4788c21101a28ac0ba8be7056a063413181b30236208c40586608127007c3b5912880b700ec00b8a570c92011202ac055002e297c53286f5009e1d8c00b901a80ab00ec00b801b00663bd40af801507060c9402a805b0132290c04e809305cd0276019815f003600543a7884d177a2d3c9ae82e50ed20dc204cc0450066057c192801b002a0f4401d80171dea1d3c021804f024e3bf4172876b012e16944788093817a364a02dc03b0066057c022801b00b6005202ac03b0066057c022801b002a015402dca2b1b2605ec05e8cf280ab00cc0af8325003600541c183d1007601143a78e2d10fa21e44288c9b177a24bc9ae87e30b120b9201dc0170066024c9c28093006601549d6803b0ed6025c3d2805a807700cc0af80931472005c52a8aad01322aa401d8691009e387455387f30241026602a809901922a8204cc09300aa1dac04b809d0066057c00d801507a2005c022800d0b4a2b4c52c8d511479024e00d801500aa1dac04b8785002e) (ReplayFast.packedGroup 6 0x46c04e804d027a24c4758426786aa1ac411486570f06068c42a426390c646d432286470da61d5a097c3e50dce1ba4768826f025e0e043c1859f048624cc75842438a7a3b643a686470da61b4426f8868825f14f417380c704823b64097874c8483219c4998240836f046c19680ab00d6024c04e80b7015e0f440db805b16ca0e0c0a6801b011e192c04286e90dce1d84172839f1976368449988511db23b441d8851e836f06dc0a6424186ea0dcc086810b0d9e090413a87930bea0c1a0dbc093065a02bc1e8811b015601ac0368611013a006c04780850dd21b9c3b082e5197624cc498893919363b643ed81b72016013409e8250836f024c19680af07a2046c05b80c9139a0adc7bc9271124604ac20f838504ea20741de80e3238504be32383bc81570d6c0a6809300da027400d808f010a1d842ea82e501fa32ec4998c9b1e5e156423c80ab12ce1d9c23f826702362244019806903820bdc18580f1044a03840db8567049233fa055c14d06b6006c042806d013a1d84172808f01fa32ec4998851012602bc64d89390fb624c44558865195e192c195806f016e016c5b282cf19fa497c2e180bd0ece094408b832d070642ac744837305060bb409780ab04860bc4131435b829a01b400d808506af17547de883086530ca402a432b829a01b400d8e4b0109030e00680c281cf0be417e81c701cd01b6036832b05c901b6036801e83eb07d49b2432787020e0c919805a85eb02142da811480db01b400d808480db1d9c193832d05ea010c2b58785004a01b401643558d62363a1a8c56b06490cc6677802c865f1d9c042432b80360caa155c4770ab23a7c4dc856b0412019c155432b8ec20212174c3d705d109be374826e864f0bd40218325803e3cd4016427b84f6095c2d14317867e015217ac64b02990ba63b3832c85bf12f436e4261a56229243558ac082e3101c394879d064d053604e808f0dc6010a097c3d5021a0ddc1ba841b083a0984121874b05be05c40a6812f0b2d0b667458a5685ab1d841bd8a68833f0b841a1819f024e28ba09bc76905c2238448787511ee60afc1a0834302d204dc50681d30ff228a209bc90f0ea20cac3b08a830ed20b8448787510dca04da166c2d122c10b1e0fd8cd4858313843a242bf8c76295215cc2b9057d075e34581d6843f497410f42ab8b0e178a154c5870ee90a862c3860e803b161c00e429f8b0e1352148c58709a104762c3811c812f132c04b428d8b9a025a145c5cf012d09f6263809684f7182404b42778bf6025a139c5cb012d09c62e3809684db171404b42578c0a025a12ac4c5012d094e267809684a31d9404b424f8ee6025a125c76f012d00c61ee803083af002c0eb41bf87d606fa0f5c75d03d5022604482c6801316ac0044247a24a023a0cbc197215108fe2d29320847b22dc735423b8c4614e211bcbb5010908be96b8084844f23fc02142218f3a19920bdc17b18fd033601380cc843f4b547f9421ba28e01320d8c02903610866014852683ff0d3c97e41f39d7e02120f3c5dd18350766136828c839f0a2c17241c59a96023a0ddd2c7017106d696680b88357468c02641a5a55e02120cfd1bf0659066e6f6805a8333454417241979b1a02e20becf9f013905ee6e982e482ef27040214175965201aa0b7cb2d00b505b667080ae82d33d4406441638b3a025a0afc63d14aa0d2450a415d94d2021419e8ab082931a3433541438d12451a006c00d035504f60068220826f003438d4135801a31c2094c00d0de504860069130823f003441c411b801a066208bc00d0bc104560068dba822300343404109801a1a6a05ac00d0169041e006847a81d700340754105801a1132080c00d080903f6006910081f3003480c40f7801a41b2079c00d227503c60068f7c81d3003485a40e7801a0d9206dc00d06cd035600687b88193003452540b9801a2bca05bc00d130102be0068aae814300343de409d801a2c4204cc00d06c5024e0068a80811f003458b408d801a1eda042c00d1639020600687be80df0034561406b801a2b5202dc00d14cd01560068a2c809f0034363404d801a2c22022c00d0d81010e0068afe807f0034364403b801a1b0a01cc00d164500ce0068fa115024ba4557402d801a36a200fc00d0889006e006902c80330c1447a4017801a2acc5548aad155e3e84623401595ee41ec172400f801a1ee40f5400d805a003c00b800d17ae2bb4724801e801f005c00680191d8603541ad933d0eb600cc00f849b0036005473a8b9502da057c6c981c507ca36dc06c8673092a19dc49880d710ca01ac0d081bd00d2003c3ba82530ffe1b82007c019001a007c24d801706b639d400d8ec3172a05b46c981c5092a035c3ad867701aa00540af83e50066003c6db40338032005c006835b003600542f480330eb615942b38ec301aa17b401d80971f762e5424a867702da1dbc4c9815f05220f945a5800f801e24c42ac88651eea01ac5f54033801a005c5eb802d15da00cc578809315d500ce00b800d06b639d2016c017001a00645eb835b003e126c00d80150cbe00e410380330d8a00fc0218785005a17a401d85651f762bc474a821f01021b5c49980d908ca1e2c0af83cf0ebe23b43ba806708f23a7c11e402d805a005c0068bd7003e221400f849b0072081c32f80330d8a003400b8bd70086))) (q (q (ReplayFast.packedGroup 6 0x16c3b18f350ece02ec903908a824302842ea85c3017a1d8c0904147839e4732090c03b1e6a06247f3901b0ece3bd477c908b017624cc428891105ce0e0c8e88b35154d02ee88388c32301028614b87630baa02842ac803b0b8602f4025809903121d9c77a8ef902da08d44a98f2b1e8e18b42b485e919fe17f47fc812120e624345de80bb023a134a090c68504c2256c92e411da39a2a7205dd181220e00dc2f487c4814304242e180bd0076406c0c48767211605b477a91cc80d32bdc1eb8a8e80932c6c1eb8a96807700ec4b381e7005a00ec02483c307820542024c03b12ce17742e185590efe07aa01dc7630ec2012401d85c304b601a414589030aba11a417e8121037a03b42b485670176123c0b382a080d3156c01dc04901b2079c034814704b602842ab811d23a600f40a6803b175d047605085570516051c08e4143828605da08ec04904b60a5c08e8015029a00e4875830b03f50536248814d0d6e4dd2050c14701421e0a0a3c0d90092079c03485d5028e06f43b382991cb23c9c2d181f70492068214cc2970092392c2ea8fe708ae3be401c82992301096e05084ae844b0ba400a404980921754016412185fa06f409041fb95ee2a9478492ef14ed048617e81c3024101263b18761009200b208bc5ed04b503c65478efb19d901263b380f1052e04742e1822501b239642ac8049046a18b42f48cff022e0ab47f34117a4663cbc448811701ae07ec02742ada11632546d58edf0f1108d6276823a844b1a140848bdb04c103c60b68297005a170c2ac80f102121d9c4b9845108fa13b44a98f490bd240247c188d681e315642e180d91e5e2de42738479039203c417b823b044a254c08b82ac83e301542be80b882cb135c034411d862a07c40f3802c80cb01943e8855f08da03b44d880bb02ca04720f8c3270baa12cc18a806500ce0c8c019829705fe0544025832712c62de40258045062608d40f8831e864f0a5c19182f70ec605f417f81c723ae0d2496e4315852e0c8c4b382f905ee036403481c305fd0c4e025804504710c2e2f68d0085e317bc188408b81161f7a176d287216d0ba65f1825085c73e5406b42df824e3c4a166c76901390a5e3b1806c821b1da4036410b8d1e0434085810f050a0ac433d8d6107ce190424286688507328c3c480230f1509ae19682678ee201b2131c07b0bf1090e125806c84831c4c388418983123c74194805a836f1cac92e41899e3a024a03ec5f30be21e1c3a2826b17a601f415c4185877e34fa0b9c37d200d05362ac8491169200f425684ef0a2214da080c6910d1a032206fc26d1e6901de5878077152902ae0428b0b1632057461b406d813a01b4055814d0036023c04286e90dce037c0358767065a04043b082e5073e175404780370b8639642d185591e5e07f423c8831015e045c02d812b0fce0322095d2d5250e010208bc0d708fe4f441248b788203392c0378767065a09443b082e5073e02742ea808f016e013434785590b863cbc23c8831015e0f5c1898481090a44640f581890efe137c757805b112248cc02740df80da037c6a38549091e041a07fc4a10cd9037e04e808f0dce053400d8085015601b408080df04850046115801081bf12043b082e5073e152404e8491091a013406f8491009a18fc24d848105ca184434286bd110e032447080ff04a21d9c29e832d1cb237dc7e3805a81ff0b944438caf11f62dbc49a808f015e0adc4f683131aba1d141f084fb0a19037e172865508ea037c057811705d20c4a06fc25110621d9c11485db1cb2496c959811d01be03fa080c01b010a1d840a681b724fa02ac0a6801b036e01b413780c9020202143b082e5073e027404786e9016e0134396863f02e609443b3853d065a159402a85e919fe09fc09587f700b60b441208f03113e0e341b583e911d60b7a095c56519fe15a43d98315052e04ac7c5843c82e7006c0db80850ec21d9c05782e5065a0f5c133412b9f020c64407829708de231c21b410180da02ac00d80850ec20b942a4809d011e1b9c0a683cf02020a74943832d015e098c133806f05060134605893310a232bc095868f19060c9c0e9805502e64b9c02d4173838e0d3c858412b85ca013460589390fb601bc0478be1090e02dc06482b700aa0d1420f812b02e60612141c6831a52323c7c290a484cf0cb4172839f013a023c37386e9029a02ac0368611016e126c7b6804d181624cc49a8939195e33d43ed8267110e09bc06482b70e8a015427c852d068a228c095828484df1af461385691ab203b2133c6910e820324193805508360cec608805a84c71d8414e80af02020cb41e782e5011e12040db8491091a01341898c0b0d0a1a443a089331272032465787db184e0c9c33880ed0836074c8e5413d827a01aa121c549020d004600885a28483032c19f82cc815702ac00d832e836f01bc09ec57700a904be1998054819b115437740ab836e046c19680ab00d6024c036809d016e053400d808f010a1ba4373876104a20b941cf83e5019a4cec2cf82290bb2176c12181c913aa24cc3c985e92366348c88b8566819b0cb404981b7029a01b400d80850ec20b941f280ab00d6094429e87b3013a023c37386e9023602dc02d8263109a04bc09c813d04ce0b8c120874d1db2191c066413d865a024c00d80850ec20b940558251011e) (ReplayFast.packedGroup 6 0x61c792829c83cf00140918cfe835b00141a985330a6a06b204ac0c1012a00143d985d50b8607e40f341f79d0e05a20d6c29d030d03063b181fd03ee06b401c8767231e03046ec81fa83fb07f40c481ad007207dc0e2823503f507f600283bb06b207a4891822883f71d44108890d0af22ef450c8a291d62285a0fbc5d50b8606b400287b303f506b63b181f7026a07f405a8189035a1d444868bbd0ece422c8b28df51d6229420d6c189026a2bf453f8b0f14922b4c5328639035a15d41678ac10922059c29e855283fb07dc2ea85c30ece156405e8459012a07f484591651bea0e6a0fec189026a2bf453f8b0f1492299431c81ad0ca22f1c18141f78ec6084c0c481f7044a1d9c12881fd1dea422c10887510af214f4487890d048e28945de8b4f040601c453e4247921e243445c8bbd260d084656683f7042108d66b885792051089610981890ece170c0fe87511f0617a40fa41f7838a29fc1098189000a1ecc2ea8767152e170c05e81f710b6026c0e98b970a5d07de53f8a65059e07da109c0050f661f2405a410f800a0eec73d40c194fe2c3c5838b89149102ce16b853d021e038c06080b281ff03fc002414d829a0422108cad1270e32ea0fec6850e6604220fdc09503cf079c2ac8215046a18ac2fe879b0c6907e62ea800503f2079e0f3883083f3001401b829d1cb2168c0fe87f70b861ecc10a8213064107de6298dff048d07d601b8b490f8907a699d8004812b025400241d186ae00120e7ce77072e22e20d5c5eb05e100163b0800480171d9c54740058016001400f419994c64dac52e41798aea295a08ecca109d101b677a81891df9002e3b1806d0ec6002a034ca931bea2982005c00b0ece01a408e80050342044c17f90bf21d605e434693e9188e340448a90f90bd22dbc5b48cce82f32aa48ad8a4523020d1c5df89a082272c6c5568a9714922c1c8758ced068e2efc9f4400b82261d9c08e8069000a05e43b180a1217e057c24d81ab03321a348758611188e2cf468090f902b22454486863f16de2ef40a4841900160eaa0d5d15b035606f20cccb1b155a2b4c02481d114c9044e3b187671df204743258069000a06840cc8207039e3bd40c481e913122acc56c8b1b150a2c545868a9d14d618fc1da8b3d0a7a044a0f4c1891dea43ac3c589331262214448888650ea205d40b781d1188e2aa453d8a931b4231cc1c18db083a343ac3c58931155a2c3c54b8b070c7e084429e8df683333be486393d521d61e2c4998c9b122247849f48198839f01a4608811c837b43ac3c5893312221d440ba8579038a311c51341a18d5e1cca0ccca4520e22f044d04181a0ea29fc5249023160d002e0af90bf040e0c0487581c520424fbc59e868d188e245431983e107be2dbc182888f054621040058195091619a20bcc6bd1a1904763b1811c82db05640c0416784ee1592095c12b02ce1c9c67f41678256118461e412b89223e14095414d8d0a1ccc01c40a5858202920a3c339035a243c48a894d180a07a444d411d800a1d9c036811d1fcd04ae67f8b48823b333488f811d23761b8c873411d95a649e48cc893312222cd41a48a1e81e30d2451540d1977a2d3c61289ed16ce10e467e40a583f21d1200cc0190e41028635892d500820a9c0fa4069820e00163b1806d0ec2001201dca93152a28dc8278a6c800b00ec0508069014a29545598767150e001406887ed153d034605280a126bd0296068803b0142057c0348015014a1d8c3b3935121d637b46fa916715262a3c346811c81a301a467780a5807602840af80690c96152400a87630ece04ac1eb814705a20e0c02980f1044a24cc498893910a221943ed8c7305ce09a42bf90ab06e605e40c681b3014a20a440480d081e303c45788c191571051e01d80a105b504ae5478a95152e2a2438486a5023b0c2c12840698ec201a208bc5590bba2eba034c06901420052034c767014200ec03480af00b60cb405c83d704a217b43c689390fb63e4402a40698142467401d80a1023a1d9c128812b0336057c2a48069022e24cc498893910a221943ed8ba90afe286416883d7070631cc85591b105ce0dcc0c6810f05021864400883d077a39fc2c241178076028408e876704a204ac03487891b721c1407d8763022d03ee5d08b49092203bc6478c65054203b401e8fe880d3057c8d78a8f14ba01a41c18dab126603ec49c412b82be17a42f68b49235e2a945758a8f14ba01a457686890c6e1d4448788651172163485541218676015208ec0a1005901a60348aa481431d842e180bd0baa15640508e5900763cac0908e4b1e5e08d431687630bd233fc2fe87670256126488c806d02be051c0a68a6b023a2aca0a6c15f22dd051e3428c2704c104ae0fe812b01b60c7418c856305d904862e180a11cb23cac01d85d50ab202f43b381471e4e11a42d181a10bd2053405e812102be05b410980ed00c6066401c81668343128c2b2419989223efc0e88c8e82db2e842b380390bd2059e3a88bbf2175051e01d80a10b86396479587670baa156405e82350c5a17a40a3814d815e0b94047805b00aa0cb419d82d107060f5c173884d18a62ef443d8c130f21051e084803b0242057c3b182ac824329ac559819916064df40a38a9c823b4df408e40bb867a0afa050c761014200ec2ea8121015e024c07e82e500aa)) (q (ReplayFast.packedGroup 6 0x4fa434a82cf03ba140c48a890d03520fb41f58c0516de2ef499a830f057a1f84023821c86e32c1c54b8a490d2a01e21b5c6e522390d9e0c4818f0ae235c49a886e50ee242421b2c18f0ae215ec1b2434580a2169416a818f0ae215ec1b2836726a20d1466c8ace86cf4ae42858a8886cb2b049a88ad2848f0a1428e82468377063c10384170ae215ec6b8935125722af456087510e16311c48a890d1a0233d45de861500f901ce00a818900e606ec1748363852e0d8662381fc80e706245308a5114ca01cc52941bb802a06ec74a8a8f05be29da0ddc0150312063c2b8857b06c24d440dd8a8886c335d479f8d6b05bd0c5e2bd828a84f73a1c13d416982d209ee18b805a84630d7c2b2812304f507b60f6823086bf1234247829d00250d765f98e5506890d6e2468d8a868b0d1452c43578ee2298a1aac58105010cee51e8ad10d2a0cea149c1271262216c16883e505be234c149869282a7054c14c4351921e2454486812716de2ef45498a3704ba2a521a3c5ab049d069e12e8a128063069c01843458532049c545433b8ea224544868b6f177a09720ddc127121e1d440dd857b158e2af419d8a7082db302c6ae816d190508a611483f30156124c009409d8ee2027219fc05b04d6021409383d710f63e3402a433d831e03e219dc12710b60b7c331809a8157464c09187dc800b001405542f5800a0bd2154c0050551067e002819e82bb00140ae4339800a4442199c0051769003e002800e823f001408f4331800a4202197c0050fe90cae002883e865300146584327800a4a72192c0051de504560028114822300140884321800a379218fc00522f908be002822e863b001481340c5800a03120d2c00503490c66002907c862b001469e4313800a13f2182c005236d0c0e00283fe8233001408c40f9800a03e2178c00513f10bb60028ff485d3001488242e7800a43ea16dc00521250b2600288ee858700144c240d5800a0352160c00516250236002808c857f00145414085800a0212156c00515610a9e0028a68810300140404299800a2b5a14bc00516150a2e0028af4850700145904281800a2b12134c0050791096e0028b0084a300145264249800a2a6a11ec70108b9063e002818f1602297c03f8af915fa2cf4487812715221b943b88afa83c715fc0f441298526078c09440478af6011a0c7c00525fe001403f818f1e46001401c8751121e1bac09390d30dea4ee211bc6890ea224345de891516de08d41c9840a846b1c04344863708321bfc32c84431b5908a60918234831f01fc0028b0b0d121d44590891516de2c643fa91891211020e3a8890d177a020c13a814d873a102a03fd26f00fd051e002890d236a237203fc005029a3fbc03f824b044904163b88228814f092c114407f829a07ec053807f020a1bd4575857b012a2aea082c1050ea2243c5f98d310dfa1bd43a88917119624345de86fb12e22bac14285a50bda0c2c12087390c3901fe00280a7034a2bd4185870521022c4c0a3807f1ce1051e002818e814f07ec05381090ea2243c11b8127047a051a123c2830e8908f60a686f5046f00140538bb4846b33fc2b24229800a4072053c0a70d6e1cca053c14d03f637d405386f5028f2a443b88224814f00140a681050ea224345de890f18a618cc0fd865f130a2c04526822913da2d9c1878307105e029c3a582cf028d08a60028b01029a04143a8890f03f61b8c589908318a637d400289850dee0e94167812b15050896002901e842f2a9453b83dd050d055e5de83dd17321e2c61281570819021e1ee80868427001411b414d9f12084c0a68750842707f40fd890f024e4efc54b4211953e000c53841f3800a07ca107c771153907f60028b1883f70014791411d87ca234c08e41f98ee2294a0f2c509050a106441b9335105a190c5ac81e4814b01ec5e980a483d3001451741e7849627220e8c3a1075e04c424e41a78a96150a0ccc005206d054e0028152830f09dc5a441859c1229620c1c20f147901a60d38216800b0a5c3b08069000a00520bccd23101d002e52e8df5151d0016034801f030e060c002800b0cda0d342b58ddb0382135c3af4117853a0042005c069030606643b1818300d2002c0c2803d03ee05e467784770b1624cc22f81168017060c0348a5d037a37d400541bda6a200b20c3c0691f1201a400f818300d20d440c18069030e06661458324830f06f43b18187007a060c0348199126624440168477022e1a1481c4199a1d606642c58a7714821cdc5768747181906f60c18069066106b618784a90a31061e034801f030b060c03487ed0059060e034817700d21d8c303857f238105e6034802c821f0f940038b4a81ff14ac03e40c18bda29dc5478e951695025635b823c80d301a404a81d1217d02563b18fe700d302543b1876704a2074406080ff02f2043c0d081c503ee459486a80690af214f431f8b3d142a4b1450c4179818202540e88186821f379c6fa817921a90306060809503a21d9c3b181c5020e37640d081bd00764e1c1f282c881830254002810f031207443b187b3020e068460786bd037a34fc0c283cf030630fc21d82c319fd02563b180c1012a061c0f385db035a00145cd834d016a348c8d9880e83cf0254060818703d206b63b390d5211615e46fa8a14830f041c0f3800506a61ecc0d6862b0bb2) (ReplayFast.packedGroup 6 0xa62005c02503fa0a5c15381e906862cf448a8b6f0d1a002c03dc5ff0ed201ce5b4831e80bb0d7c2b2403b8a0a0c7a012c03b004a29841a18a26807700ec0fd802503ee285416c857926a22962023c35f02cd00ee01280470ffa00940c483f30076002a023c02500e6011c1a1868d033e04dc5184047808e00941a1834100e60624385868d0602286409388e112621e2499787d90bd217dc2b2848100b9011e01280730dca011a02ec66f0cd2065442040478686092c5144025808e01cc01286e506ad00a6013802910ad011e0128073018a066c3b6804714f62c3402e8fc900e6066c02380c514f600943b68b0d00ba4ad409c818e80bb0b3c3a886fb0c6607444868bbd169e1bf46518bd51911011e00580250eda066c062836900e6184420b868d167a1bec4878915121a2fcc67a8c0516de2d3c37e8d31008e0174527931313122a140ee8285059e0c24438888b02aa0fc4132807b1ad21364337807d0545017659e890f17e634c437e890d177a314c34686fb0e1618cc3c485f700ba0b3c0a78ba70db1017659e890d177a24545b78c0519ea255451a828510e20172023cb3d121e2fcc69886fd121a2d3c48a8b6f18a61bec3b6818f0c96081c0528989150a0b3c73b8a31059e0a1434681bb008d02961038b3d121e2fcc69886fd121a2ef448a8b6f18a61a3437d83690c96105c3858c470c661e242fb80a5167a243c37e890d177a245467a8c53036902963468955142e19740ef828f008e19040a44079988e1a343858d0102b22cf44878bf30dfa24345de891516de33d462986fb1bd6029416783eb174e146403c81dd266906d61678ba700f102964aa80e50149031601281b50ee203120dac0250016063c3b6830106d2192c0398611082e2cf44878bf30dfa08a40cd8d310df606d40dfc771213d06d659e890d177a24545b78c0519ea243c629868d0e16311c3ec8d010bee19740ef828f02921d243208ba704ea21bc02e80471425066e127802481cb1bf437d8deb050902960ac8871118a098c1f7403b8026048c0558cff1a890096012807305aa29ac3728a6302de1d444a88a530962092a012c0730016105c01281a9121e24544868bf318a6049c67a8c0516de2ef45a786fd17522a4c51b819b1a621bec14280a51dea29b401d81dd0a061da45088a9d02aa1f640df8310814b1bec14288710c22105c18080e500bb1a343858c471a0217dc1f7805d03b6029426c849f0cdd066e0cd81a993422cf4522419b80a2243c0938a9d04960d42012c18f00e6081c012819b1dea105c3468b3d0df607444878915121a314c0938cf5177a1bf45d48a6d01ca01e6346870b1946091a012c025031e01cc03c819b9526049c4878751256a04e69a893ee80f32cf437d890f17e6049c698807901cb2a7403bc7690dca01da03ccb3d121e314c5d486fd050a21244868bbd122a2dbc67a81270d1a081c0c7864b082e1c2c62382b91a020f3c3a28a190026008c22081df008d009610380730016184420b805100f200945868a7b05262a4a012cef500a21a3459e81d1121e24544868c53024e33d45de86fd175229b454e8ca30e16009203cc079144e16041188abc80f301cc372824b00ed01ce532807306e201e405fc76d163501e65838a6500e61ff49f4890d177a24545b7837106d2292420b825d277101ce039854714c901ce0c78059945607142c093511581002e00581f2808f0bac1588829017d002e20b800b1e3a01cc0238a5d12da2bb457881b514ee29047ac8a23167a0b3c03c81a90a06245448681d116de2d3c18680e501c6099464b8d610c821c1a023c19b0436105c0058073008e01442d28f891e3a040437d83af0dfa0e841c780510f0a105c02c40478afe011a039c00b1e3a063c325820700e6014416a813912da2bb457881b514ee288c59e86fb059e243c48a890d1cee07446298b6f169e1bf417582b1050a20a40dd80bf836602fc1f341bb83c2358418680e50cf504e609c807300163c741b383448273002c78e836480e7066c00a820700163c7420b807312da3a545768af1036a29dc59e8c47059e245448683eb03a233d45de813880e700540058f1d037601ca09cc6fd004b1bec123400b80160b540128139036a290403c876d151d04e610d8f890eda07dc02885a502020ebc1c7919e804b002c1fe8013003e0f14016400b833604e47c48015004a0dac005402582723e240128015082e086c0fb821c827304e41a1898d04a706f400f4139802a3e2409c8aed167a1b944878aef024e1dc454741399f12086c0c78207082e1a3459e86e50e16311c4878915121a0c2c68083cf024e33d45de813901fe004c03b8a8904a60d6a09cc3f30156004c12b8d4480fb127c3a240598eda04e49f4890d169e24545b78cf5121e040477a8a6d12b228dc73b82eb00b207742818875111e0c340aa826507e219bc03d8d691c8a122a023c139004a00540238a5d12da3a545768af1036a29dc5208f591a024fa462382cf035224541f581d116de19bc37d8452808f04e40238f0f02de29845328d012072311c48a807d1219011e09c804706e629ec52282cf13421a9c0df81d1121a06a45de8d83183a3fea1b9c139043b04049f4870b188e24544868d0100fb33d45b78bbd0be217cc385857b0c2a017403e830f0cba077444682a2808f04e45838a7f1492)))) (q (q (ReplayFast.packedGroup 6 0x5c01880530062005c002800b16ca017404e818f0c96004c308802312ea2b3c53d9071059e000e00185430af2214464d80c7010e497c0ab887880470e640058b650e161a347b986fd188e011c68083af121e24541ee83df0b7a16fc6298cf516de2554158828508a6209c011866916b2076426d405380162d945548a6f1dce2a8434682df02b201e2018c017000a002c5b2805d013a2c1c4be8aad15a600c453f401780a61524002800b16ca017404e818f0026184400b804712ea29ec0018543122202f43a88f5b2569011e1cc800b16ca1a347b986fd188e0ebc48a890d12320f745b78bbd0fb6255437d804680a700140058b6500ba02740c7897d0302014c9a8891100e74ae43a84017800a002c5b2805d013a2aa45568a6f002e1b9434690bd032a092a002c00b000a0a0c5358b0d16362acc7b9890f213e049c1074029a68a052c0968284800b00140a9800b02be00141808029001625440b78a6114aa29947878a590ea21bf462383df121e24544868bf319ea2dbc5de86fb1d1e0792014c0050026002c01480c30352243c48a890d123224445f98cf5177a1f6c37e807312ea2aa45678a45050e0e644bf86fb01ca0adc3538509048220dc3a24073921e2fcc37e89190fb624345de891516de33d462983010c221c2c3468c4700e60e6462c838709ca011c2848e8f106e10645ac80aa818700a400280c30ea22cf49f68174818700a4002801327de243c5f986fd12321f6c4868bbd122a2dbc6298207060218443468c4700e60e6462c838709ca011c2848e8f083202ae10c84da80e7002c8104029838a0016005802902ba0a5c0fe832f167a311c3468005122a0b9c2f48b6f0ee201ca014c00b02be00a45328a610dca298c0058a55188e0f5c0fc4047873225fc4f6870b0d1a020c0238423056e0b2a023c083084607443a482d3029210644204029801602ec0c7801301aa39640558047005102ae0098e59001602ec0c780d526a200a695c82150ea22de4487806717e608ec0b093270b3e17a462c8ee71a01004e00a80130172002c19f80ae80270054005815f00260174014801e80bb002c19383628053017400a800b02be004c04e81810352243c486891117e6314c5de86fd0052460c10b8d870be6029465189ed14dd017600a800b02be004c04e818f26a2017204ec00b14c23d8c6238a6480bb002c009801502be4ae43a8890f18a6244401482170af60842029c00b20ea0a1c5564013803e002c0af818f002600b4023c00b1e6a3d6c0a089dd1d7a030a009c00b02be06f40c7400b802603140c4800b013a02aa009c00b010a045c00580c504f6032402981890452002c055804d011e0b9438580c504f60324009805302aa041a009c0c50312002c029805b010a004c9a88047065a01ac2d5838f022217a402e4053801602ac02980c50312027648e816880a705b4005804d01f2007c005808f05ca1c2c05c805b010a105c04e832d01d2049c029935111f224c403787890f161a3c07f416d80160432062c00b010a031408bc08f01971b94166404380860212062c00b04ce02ac062800b05ca016c074832d010a049c42d86b1123a024c16f8bd9013502ae00580f880871bd402140138d7a02ac1f9931f08d6004a062c09d00160314035805b010a0cb402a80cb022e16ac125801a818b031404e8155801603e4172808f009a1c2c02d808501d20cb49a8812705be24c404987890f160d4c2f483cf0aca26c424984710f8a157203fc07f065904e613380e8818b002c062809d01d10316062801e822f0b441c7820c818b06f419e409d8016099a03fc08f0dca0272005c07f018a002c2ff8b490f5a17fc01b856525f2168c5c191c680ff045c09c81530272002c03f8cef0665053e1f48dac827304e408bc3230312002c0628037022d04e609c800b00fe03140d082d88273053c09c8155001601fc0b68a31058a3b6a0b6c00b00fe03140cd81a1032a1a9401d816d15110656167875103a2243c4868c53177a2d3c37e80290329066e03f8a170af229cc677858114e106566518bd5004905b63728771157d05662d5853d0ea218cc487890d115e2fcc5de8b4f005603946518bd506210556005807f018a247409c815512a229ac51989a102b212c42168a5282b3061c16c4155801601fc09c891d02aa05b42bc8ad902b228f20b6c91d142628c40acc6a7026e041a0aac14f0016031403f8139123a33bc01b82611cb21d442d1890f04fe2fcc09386fd1a6205542c08ac712c22a2401287710bee4a3c6804155929228c450c80250ee217dc0e68d00829f002c0628187020e09dc13681f50ab504e6005807f145615e45698cef0db504de7b681390e0a4222062c13703ee031209cc4910d5e3234111856c826f002c062832303120abc5c08224818b002c03f802d19de007a052cc1d0a0100ee167812716a1009631985008017002c3b68025014a09440fe8297054e07a41a18b3d121a2ef448a8b6f0d1a0b0c19782831a021e2c0ac80c500760afa062cb4f177a0d0c16781dd26664cd450880e3097500ee012828303fa0a5c15381e906862cf4197868d1a02002c48a8b6f03fa0a5c346877100760312005c025014a002c16d40c585060da44868bbd122a2dbc0fe82970d1a105c180877102da0b02052c025054e07a41a1818f02a64d441aa407d8af2) (q (ReplayFast.packedGroup 6 0x348423688bb053a130a005c00b233a3cc41c481e70026005c3448b0d15da289c8ad8f4c802f2c0c11f8aea80271d441d78915121a16942d88b6f177a2bb44b68af7046a2baa005c003069e34846ed835f046211cc2b485650ab203bc15085111ba2167c25684ab007202341168c4d075d001617080038016000c02d80af0242000c002810d05c900163c28003011e002c057805b016e0214002865f0026024c07e833d059e150c143864b10a2326c043887b10f22fcc5de8c590dfa27b461288d30df604c436c401380261e1400181390006016c042800525aa010402e8705079e0cb404f878a802703e4001c00b02be000c00281fb14ca004c3528a5719de0612009c751121a2ef448c87db0006004c51980230ee2005a011c00305aa29ac532800b14aa0a9c269861302661e1c801401780060c72009c0050006002c16a81fb0d6229945358a550ea224345de89ed12321f6c153895100263d8c3c5805f056a30943c6870524ba087c6608fd1028a029401285188027000c16a8a6b000a002c96a805d0e0a184a001c00300260a6401381988027004c00180170eda0a0a009c00300260afc167800b017607f40c7800519de0a04352875112321f6c4868b4f121e219462982ad0c96197c124833905920e0c5f392d318e5005e002800300260afc00580bb03fa063c67782810d4a1d444868b4f177a0ab43c283dd19fa1e2c65d81d30e0a0b04802877105b5004e001800b0176063c0fe800519de0a043528751121a2ef448a8cf5000a002c009828302e2010411080db010200dc0084013800a33bc14081fd00160ab43c280d500261dc402e82c104a20cc464982b71ca21d142f4828b0a423964993401380160ab4002824906321f1c67640038046011c01380030d4a3852001c0270006008c00b80130732002c05d8751075e243c01d803100a100ee56c83470075009e00580bb031e12dc0024003808e008c00b8013001602ec0c7864b000a197c02980270d4a2ad45388961059e0f7400140578496260a029c0050046005c009800b0176063c3578f6d09221c1433f81d300a606846ba4053859e47fa013c027008e014c12740278f0a011c0118017001602ec0c78005004e3be4352801f034229c4544812700d9011e6a5802380ae1db402c8023001602ec0c7800519de005c0098399158e2a1435282cf008d016602b8023017d015e0118005001602ec0c78cef002e004c01d852f00ae1a1413086a5036e29c4544812707a20264025885b196e3f1202bc013002e002c05d8ef50732011e1d78e6f093900ee58d8989158e2a1454e86a50321008e00580bb031e001467780170026192c32f8023049e00ec1308207008e1a945388961059e0f740d782870c9a062c42880d110f2021a023c785002e004c1cc800b0176063c32580050cbe25f483a8a7f050e0b3c2a181af10a2326c1d8882b24be028c43c80f502ad00ee3c280170026002c05d875100a624444be9075050d008e00b800b0176008c01386a514e200ec5444027802e3bd400587851df2004c1cc80bb0ea212744888027050d008e53f803b152d005e00b80130732002c05d818f000a008c02c807300ee1a9c023805d04c2015c527404780b2002c05d80130732005c011807300ee1a94353818f000a011c02b810680ef1d441d7890f0b5636241ae407380b2008c00b800b0176063c002878500a61a9c35280470306017696a8b3b1a4e010202ccd4b0047002c05d818f000a33bc011805900ba243c3a882610d4a01040b88ac680bb049c37284150eda06fa02cc00b0176063c0028cef0a5d008e00580bb031e001467780170046014c13086a525aa2cec0208705079e349c3c5809f1511014e0098399001602ec3a883af121e243448c85b118a62ef43ed86fd070e25fc017c9ed0049008e00580bb031e0014677802300b20982011c00b0f0a035405d818f000a33bc00b801307320ebc2cf85a504662bc200bc051002e008c01786a70d4a093c023c04700a64de45274053800a4c3c3a14047800a43549878ab4805f005c0e24023802e002c05d8751121e049c12780f6802f014400580bb031e0014677801704c2092c0504017801602ec127805100260e643a8890f1222314c0938387152e2a743728287049643e2009c00b0176063c0028aad00261a9454f8cef2041004e00580bb0ea2243c0938a870ee2002c85740058026023c04280cb0009004e002802303fa0a5c346801305aa3dcc0288017053214f43b4891516de0a5c00282d506560c7c1178667028d008e00b93ef004600ba018c76d06b900be6a58017800a002c16a80bb031e1db40098017052e07f4124868d1ee60e0c168849d122a02f45b78f5b050201ec18b4017800a002c16a80bb031e1db400b802f1526049c487875103524d4495a402f802e008e00282d5001602ec3b68076802f001400582d50176063c3b68a9706e2049c9a8890f00e5004e002800b05aa0ab405d8aad15522cf448781270eda2a1a002c00505ca023c026870b001602bc009893119da09aa009c05b010a049c03f4005801600145b2818f0c96004c1418a6b161a2c6c4c48ab3150a1a347b98399059e2454486891905de0ebc01781d119ea2dbc5a787db0dfa0bcc37d802905620a146b08827062206cc0ee91a716b1004e005800516ca004c308809d00ba) (ReplayFast.packedGroup 6 0x4ae43a8890f17e6000c5ee847f16f2019c11d87691b7a167c0bf811e80bf000c3d6805f0ebe019c0a8405b80e600e4000805b00f2000c3d685ff17ba085497c90e11e8e07241db82fc80f300e403980778122000a02dc0030f5a017c02d4073a4de000201cc03903e501c654b885d155900e601c802c80c7000c80981c706b22cdc1714039803e001c001800100a21bc41554017880216945a04007988a00060008007052e0a0c1738360800f00040038039002e2c344c48a9d1566005458d868d03222174542859f0b562b64029805d8006071c60891d9001e196a00bc0030072001c00b897515262c1c258875100ba06a200bc00300720004003864b00c601c41eb8c4712fa005c95c869518222922038c959152e1a3462386fb0dfa0f7c0414063950e257455684b1167901265ed8002807300e412582ec807300e41258ca48073000c00080070c96092c0248c47152e25f455681130072017660892b8809343e437280491559015e6088002802f0f5c01c40018006001c00082970506005c19781fd0d1a015c59e8c47061624541e782e905162dbc1a687f711a2074c11780650425015e0008297065e0a0c124800700ae0afc17482d71b42077412893510665015e003800100da07ca00bc00105060a5c00381fd0d1a005c3a88c47121a0f3c1748bbd00c6023402b4001800e000485f801500b2014e001847f09ce014c02e804e80db000c1a68ddb00b71d7c029c47900ce0544012404188ea3502012c00309ce196c0e3804e8003001c00080198d0a0062010c0650551006695c8b2f27de1a340e2400180821d44487890d17e62ef45a780250042053c029914b0bea01a416b83e5169632847b3805b230235ac183830f0002038c365853d0a52073c00c406992aa12c453f4053800e01043a8890d177a009401080530552000c1a688d1020e0196001834d1822396401e880f1f8e11ac1ad8565095a22ec2648f8b0c4a0a748794053811a014c1e7805707ca452c2f68a7680af000c1a6805f0ebe019c3fb8bdf01de3a0c15981c70999014e3c58be31d2900860128751121a2ef4020800700a61844010805700c7000c13b834d0046234403183b904e6395c91980dd01a6013c0b1824b0caa025c669406380060d3446882770ebe09c41259181079e0c6c0768ee904fa058a02fc003069a018c1dc813b2466495a02dc90d169e2ef4087890e80a7007c012c0030ea20104003801700b611fc5bc80670ebe01740128b0712ea12c2012c751121a2ef45a7890f004a01642c0805280bb000c23b871f1eb5016e4868bbd000e016c060914a80b7000c1a68ddb00b2011c02784e6808f0aac0014017800e011c0168277002e09b4797855b0aca022c24c40599076000a029ca3b066a29c2020d06b0082001a023c00308ee3d6c009871e8083000c8d0847f16f228642c08a89007711dc1444039988e1d4442e890d123200e45de87db181639b4272869880730f5c02f40318b7e22d2010c3e505ae2ef45a78db7194230940104025942e01c40f0809a8043234c28c40078042001c0a94021800e333400393ef000e008485f4023800639647e3816680431a243a8890f11b221cc798823703cd002e81590cc800f008c5b1800704b61d444868bbd122a2dbc1418297065e2fe4637400780462d8c3a8890f122a243446c8c0516de2d3c439800b000e2c343868a85153a2c0c527817b0dea105c16b863703ba1c045b68129061a325c45c83e30a0e112c05682bd061e01a41f340078016008c5b18751121e2364439890d169e2ef40f38f310962053c0038a4514f602c40e582d71696026c7b385f5194200640ea80e3062239fc204400ba0ce002c00b802316c61d4448788d910e63cc42588b0716c61d4448788d910e612c4010401784da156c00b85588047002c01182970506096c31b868904920b0c3088751121e24544868b6f177a2d3c9978419004a0afc16b8db70136234c45c81e103590096001825b0d121d4448a8b6f0c6e24345de841904924cbc48c87db08fe009c103914f0702009415682e704d225fc623841b04be0aea012c025014e07f2013c003038606e47a18164804700e48338751121e2364439890d169e2ef40118f3103ce009c003c14f046e1f6453c912b05ae0f9404d80071cee0912013c90714f5008e0058f3103ce009401c8005040e1d44487890d11b22fcc432887300462c3458186370e022acc1c48c070b3e16c42d7855908b219440d882dd040606342c1402580060d3c72c81231a4233fc2d185d300ca1594298849308620b8a011c4b1160e008611b8afc802f09dc72c81671fca058c1258cd304aa0332005c00b002e0a5c124828304b60a2c15f82e90d121d44487890d177a2d3c3c58d810afe001a00bc00b1e62079c0a18751121a2ef400b8b0315d629e41f28be2802f1d4448788d910e624345de8015046e2bb42f680b080270a3460d400b8016078c145400b80162d8c011800300162d8c961890f11b221cc8ce834d03ce4684009838107260e4417b81a302ee005c5188edb0a92126c48a8b6f180a243c45588d9002e2c3457b8a4f0c6e00842d286ff184608f4158888b035622240eb84630952163a00bc237228d002e00592b7002e008e79883891392004c12540178006002c95b834f03ce32d4009838105f2467417189c90006))) (q (q (ReplayFast.packedGroup 6 0xbe0178007213d00be003802f0ea224345de8037000246048bd8417008a026401e85791b3100f601b8001005e001c3a8890d177a46048bd8045122a2dbc005858b00a6065a017c007005e427c01b8549007a001c8578ca500c21b944be809680c3001c872403d800200c4022804100a2020c02d8178805f001c84f8037000e1d444868bbd230200bc1e78020805f1d44003890d177a42bc65290cb0bd2001c3a8890d177a24545b780010aca1204443824f161e25e40a686fd005d00860038001082e00c4022804100a2022c01e80210136021c5bc8fab003e02440468060812f1d444868bbd012e243c5f98e8f122a2dbc31f8c0b08320f84454407380e62de204dc0670056012a04cc90d177a24545b7800106d228c451381a71451025e1ef8eac806f00440fe810500010086000836900422b6419d8ace805f2d9c0174009801200da001ce9f0005025607380028123135c001408b8fee000a044c2890005021e3af80028107395c00140818412000a03dc29b000501e6823800280e711fc0014071a3b2000a002c005074501a68d5800280c7342c001405f9cba000a02dc8d10005014614a80028097342400140459862000a020c34d000500fe06c8002807b0bdc001403b85fa000a01cc2f9000500de00280ce806b0eb40014031874e000a015c1c90005007e0e08002802f071c0014013869e000a008d3bf0001002e1278000800f1dc4000c00300020c8c008800705fe00cc0058013038e4764919813f04d209e40f6876902fa005c3728d4a802f138c001400b800e002c00040078006004400080171bb20ff43e18013003e1eb4003802b009e2fbc10082a526c100ae02f8072802749bc008c013002200c408380030002004c019802b2466476409f826904f20c8c0e386bd1a8208e4253826e8063000c000801300660c8c01581c723b230449198b3701b2012c06b873504d100ae0008013064a0d241944013800600ac0758012804328f41a58a1e8027000c00f801300020c8c01588d1002e376408380210045007e00f80138006005c00083231bb2376c015875f00ce2de40158001002e000c1918dd91bb61d7c0168047002500ae00b8001005626341a5820a802f000400b8031004e00e2018c003002e3f4c01b8030802f00ec00b8035020d005e00b8039000100ee00b803100020c8c01c8003038e0bec06c8b79076e018a00bc003007a00ec0e3803100020c8c0918e83002d00f6001803b24663d741dc9351004900ee194803b0af20c5201dc003000200c41918ddb1a42019c2e98151008a012c0ff84d6806300040188039005a00d600180351cf500e60b98337065100c6018802c804b11e40124031800600c4919803580823d72018c3130afe0ca2015c251069607a200bccff0acd004617f800080170ab41a481e8800f3e74008400180060004075926f000e084c00382830492000400b86af00160afc17482d70922368c7b6400b8006000400b800703fa0a0c805800b04a1005e00381fd05060924000825b166a24345de8b4f002e001c00082f1025607ca00bc2bf1696026c38281d30069004600187ad0021001e0008007002b03ac0014007800e2722008c34d07fa1f0c0448602800f1da400381090ea2243c5f9824b0022005c200859f0b56003c4b28014801f156c007855880231da40008007005600fc00880311dd90046001834d058e4ecc5ef801101da1c949cf4031800e04243a8890d169e2ef412586cb0062185c4868b4f00b500ae3b4800702121d444868b4f177a0004157824b0d9600c437a8971005500c6000865f16362a5c53f82d70239001e001800101d6001a013d00b0005002e3538136800f27243b489c90002001c0058ef909222d245d0937502d61a149b482270ea200d448681d3169e1bd4951400b9392002c0038001261e04d43a8890f17e604ac00b400b804e001c0008187261e04d43a8890f17e6100400586f50231009e0f382a9000200e40f340078006001c0758000800f31140018001000e02d200acad900622a2a003c0070006000405a824b007600046778027007a04d4028801480b701a4258893d1ecd0146001849116922e847938d9b19fe180423f815123d20a44393824c802b1d44486800119de0054776890700d1009e000805100061adc1ac8d211bb6174c239853509ae009c27981ef0dbe3302028c095000100ee0018001016a00041258039974204ac077936901f500c62588ad280573bb437a84b1160500a692d8002800f109c000c00703d20d5400381e904920a5c01c8001005201f400182ad0bfe07f42b2847f0902054401d868d04b6040c31b891516de0c84334402983fa0a5c346807d00061da43d685ff052e2f74980856501c20c0c240819d0f460c7c033873111ce34847e3886104a20afc0ee89d0800f016c083800700ae00e400085ff0056016c0288183006206a4487891512322fcc67a87db005216ac2bc8304805300ac01886a70df6016c01c8aa1159e25945458389056e217437e80290842167c9f58b58806300ac02d800100a22c1c56986950b5601c2015c0010ed201e4000805b000e01cc02890d900561a347a5402b8ea21bec48788af17e61bf466e85ab0a7a00ac01886e5056228a45828a7d05ae02cc0e7407980b60712039c003069a27a43e1405b8072000402d807300f2) (ReplayFast.packedGroup 5 0x64c9cd400f800e000400d8001000e0044002800f0ee203ca007c01d002e015c32d80130ed2001c000800b0032007423c806f0df61bf40088093000a013417280fd0e161e2c4998931195e2194007826d0aae025402f8381065a042c69b401384a60072008c0070002006c3b4801900020b940268005002601ac38580108027001c000807f000e0064000804d05ca1c2c00e8005015e0e241eb8ced12721f6c00f80550042004c0644021800200647bb80ae8027004c02e807b00c5007e01680038002001c00d876900020064001806b009a0b9438580050023001c000801b04961dc42d581148007000c03b801c8007000c00c8001009a0b9438580b9000a01ac00882f48007007402b8477000602240404005800e000400d87690009007600c80010085001600080f9000a01bc00e804f0052041c000807303e1007600080590279001600080070036001c00c8001000a013407c80570202032400e807700d616ac29e801f09360b943b880010032001c00586fb0dfa024c0ee870b065a046c2328c5117ca24cc49883930c8232bc45582850cde222c102401f800e000400d8001000a03e4036804100b6019200ec001009a03e40028019000e0004011809305ca1c2c00d877100ae03240ee812f0039001600c800700020134172870b01f2105c05c800d0bda16943c486fd0df624cc4988caf1156015c064810119ae205c002804700d5001600c800b0e1614f40548125000a0db426f836f0c823c0a00ec00101260cb408d85168033000404740118002099a006c0010485002e00080b6800f0214000c0010d0a001c0fe81a50d4e01241284007800e00540084007800e006400040078022000412d8689052d0006000876d001607a403e8037002a002c14181e9052e007c156834903fa001c1938c46800f007c06a80370002001c00e8021004a00040398035005600ec006804f03d61952006c073006a00ac01d8e590136019c793829f207e0d6c0064025802601a40394021801607ca00fc00b006e00040228251052e07f4197801f057e001c82682c0803f00dc000854900410076005803703d216040f980df0501002e01b802f001600740138dd9003e0bfa00ec00b005e00dc00e800702fa42bc37280f0803b0c8c02d80010062011401c8dd900a205e2005c02f006e00040058025004e376417f8007003900960178323006e000401e82ff0066005c02b8071009600fc012403d805e152401b8001008a3764010c3f3004100be01b8015005d007e000803100820144041805b00ea31a200ec027006201041f98051010601e404d8c690456007c7da911704b210d41bf815b0039)) (q (ReplayFast.packedGroup 2 0x1c000801b0ed2000400c800b000e007400b865b08b21bec37e86e5009a000c037868f001e01ac0088093000a02bc17280fd0e161e2c4998931116232bc5f988ab1ac23a3c13a82b1078e1124402800d0b5615dc0048554802703cc3b680010032013400880930192077400293d5020202bc17280fd0e16) (ReplayFast.packedGroup 0 0x2005400e4001800e000400880050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470466 : (runProg 6 (evenMask 217) (s2470466,get4 s2470466 0) p2470466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h76 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470466 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z947,Z4006,Z947,Z947⟩,Z1570,(R u107 Z2415 107)⟩,⟨⟨(R u71 Z302 71),Z3618,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z4074,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,(R Z2645 u123 123)⟩,⟨⟨(R u44 Z545 44),Z3832,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1322,Z4151,Z1322,Z1322⟩,(R u7 Z1973 7),(R u54 Z2771 54)⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,Z1481,(R u44 Z2243 44),Z3200⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3483,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,(R Z4023 u76 76),Z979,Z979⟩,(R Z1613 u64 64),Z2464⟩,⟨⟨Z368,Z3689,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1822,Z2662⟩,⟨⟨(R u6 Z635 6),Z3874,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4167,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2011,Z2829⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3952,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,Z2330,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z4040,Z1019,Z1019⟩,Z1640,(R u57 Z2502 57)⟩,⟨⟨Z425,Z3746,Z425,Z425⟩,⟨Z1191,(R Z4109 u120 120),Z1191,Z1191⟩,(R Z1875 u5 5),(R Z2694 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3899,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u57 Z2074 57),(R u54 Z2872 54)⟩,⟨⟨Z880,(R Z3972 u120 120),Z880,Z880⟩,Z1525,Z2351,Z3317⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3579,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1060 6),Z4057,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2595⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨Z1269,Z4135,Z1269,Z1269⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u76 76),(R (R Z2169 u108 108) u122 122),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z913,Z3988,Z913,Z913⟩,Z1544,Z2377,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z4010,Z952,Z952⟩,Z1579,(R u107 Z2421 107)⟩,⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4078,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1758,Z2649⟩,⟨⟨Z586,Z3839,Z586,Z586⟩,⟨(R Z1344 u59 59),Z4155,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2808⟩,⟨⟨Z792,Z3937,Z792,Z792⟩,Z1485,Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,(R Z4027 u76 76),Z992,Z992⟩,Z1624,Z2475⟩,⟨⟨(R u1 Z377 1),Z3701,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1837,Z2666⟩,⟨⟨(R u6 Z644 6),Z3878,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,Z2025,Z2849⟩,⟨⟨Z856,Z3956,Z856,Z856⟩,Z1509,Z2334,Z3296⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3546,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1031,(R Z4044 u120 120),Z1031,Z1031⟩,(R u1 Z1653 1),Z2511⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,⟨(R Z1213 u120 120),Z4114,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1884,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z691 7),(R Z3903 u76 76),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,Z2117,(R u57 Z2927 57)⟩,⟨⟨Z889,Z3976,Z889,Z889⟩,Z1531,Z2358,Z3321⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3595,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4061,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R Z2615 u59 59)⟩,⟨⟨(R Z500 u43 43),Z3803,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R Z1293 u58 58),Z4139,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),(R u54 Z2757 54)⟩,⟨⟨(R u71 Z729 71),Z3921,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z924,Z3992,Z924,Z924⟩,Z1550,Z2382,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z4014,Z964,Z964⟩,Z1584,Z2435⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3654,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1780 107),Z2654⟩,⟨⟨(R Z601 u5 5),Z3860,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4159,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2814⟩,⟨⟨(R u1 Z804 1),(R Z3943 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R Z2299 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,(R Z4031 u76 76),Z999,Z999⟩,Z1629,Z2485⟩,⟨⟨(R u1 Z386 1),Z3710,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,(R Z1850 u108 108),Z2677⟩,⟨⟨(R u6 Z651 6),Z3882,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1382,Z2039,(R Z2855 u120 120)⟩,⟨⟨Z866,Z3962,Z866,Z866⟩,Z1514,Z2339,Z3303⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4048,Z1037,Z1037⟩,(R u65 Z1670 65),(R Z2565 u58 58)⟩,⟨⟨Z443,Z3767,Z443,Z443⟩,⟨(R u57 Z1223 57),Z4118,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R u54 Z2706 54)⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u44 Z2130 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z897,(R Z3980 u76 76),Z897,Z897⟩,Z1535,Z2362,Z3328⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3608,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),Z4065,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,(R Z2620 u59 59)⟩,⟨⟨(R Z521 u76 76),Z3823,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1307,(R Z4143 u120 120),Z1307,Z1307⟩,(R u70 Z1949 70),(R u54 Z2761 54)⟩,⟨⟨Z742,Z3925,Z742,Z742⟩,Z1440,(R u44 Z2235 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z929,Z3998,Z929,Z929⟩,Z1558,Z2390,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R Z4018 u76 76),Z974,Z974⟩,Z1589,(R u44 Z2446 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3663,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2658⟩,⟨⟨(R Z627 u69 69),Z3864,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4163 u120 120),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2820⟩,⟨⟨Z814,Z3947,Z814,Z814⟩,Z1494,(R u125 Z2305 125),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3514,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,Z1636,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z405 65),Z3733,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1184,Z4105,Z1184,Z1184⟩,Z1860,Z2687⟩,⟨⟨(R u70 Z670 70),Z3886,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R Z2061 u120 120),(R u54 Z2862 54)⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,Z1519,Z2343,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4052,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z466,Z3776,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4122,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1909 6),Z2713⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z903,Z3984,Z903,Z903⟩,Z1539,Z2369,Z3337⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2639⟩,⟨⟨(R u44 Z537 44),Z3827,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4147,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),(R u54 Z2766 54)⟩,⟨⟨Z755,Z3929,Z755,Z755⟩,(R Z1453 u61 61),(R u44 Z2239 44),(R u54 Z3178 54)⟩,⟨⟨Z937,Z4002,Z937,Z937⟩,Z1565,(R Z2404 u43 43),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z948,(R Z4007 u120 120),Z948,Z948⟩,Z1571,Z2416⟩,⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4075,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1747,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z548,Z3833,Z548,Z548⟩,⟨Z1336,Z4152,Z1336,Z1336⟩,(R u7 Z1974 7),(R u54 Z2776 54)⟩,⟨⟨Z781,Z3934,Z781,Z781⟩,Z1482,(R u44 (R Z2247 u43 43) 44),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z985,(R Z4024 u76 76),Z985,Z985⟩,Z1614,Z2465⟩,⟨⟨(R u1 Z370 1),Z3690,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4093,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2663⟩,⟨⟨(R u6 Z638 6),Z3875,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2013,Z2843⟩,⟨⟨Z845,Z3953,Z845,Z845⟩,Z1502,Z2331,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z4041,Z1022,Z1022⟩,(R u1 Z1647 1),(R u57 Z2503 57)⟩,⟨⟨Z427,Z3749,Z427,Z427⟩,⟨Z1194,Z4110,Z1194,Z1194⟩,Z1879,(R Z2695 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u57 Z2081 57),(R u54 Z2875 54)⟩,⟨⟨Z882,Z3973,Z882,Z882⟩,Z1526,Z2354,Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4058,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1715,Z2601⟩,⟨⟨Z477,Z3787,Z477,Z477⟩,⟨Z1281,(R Z4136 u120 120),Z1281,Z1281⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2754 54)⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u76 76),(R u107 Z2214 107),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z916,Z3989,Z916,Z916⟩,Z1546,Z2379,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z953,Z4011,Z953,Z953⟩,Z1581,(R u107 Z2425 107)⟩,⟨⟨(R u71 Z312 71),Z3644,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1768 u43 43),Z2651⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4156,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2811⟩,⟨⟨(R u1 Z795 1),Z3938,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2283,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3498,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z995,(R (R Z4028 u76 76) u120 120),Z995,Z995⟩,Z1625,(R Z2482 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3703,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,(R Z1846 u108 108),Z2667⟩,⟨⟨(R u6 Z647 6),Z3879,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,Z2028,Z2850⟩,⟨⟨Z858,Z3957,Z858,Z858⟩,Z1510,Z2335,Z3297⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3550,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1032,Z4045,Z1032,Z1032⟩,(R u1 Z1655 1),Z2541⟩,⟨⟨Z437,Z3762,Z437,Z437⟩,⟨(R Z1214 u120 120),Z4115,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1889,Z2700⟩,⟨⟨(R u7 Z694 7),(R Z3904 u76 76),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R u44 Z2121 44),(R u57 Z2928 57)⟩,⟨⟨Z892,Z3977,Z892,Z892⟩,Z1532,Z2359,Z3322⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3596,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4062,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1722,(R Z2616 u59 59)⟩,⟨⟨(R u107 Z513 107),Z3806,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1294 u58 58),Z4140,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),(R u54 Z2758 54)⟩,⟨⟨(R u71 Z730 71),Z3922,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z925,Z3993,Z925,Z925⟩,Z1552,Z2384,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R Z4015 u76 76),Z966,Z966⟩,Z1585,(R u44 Z2436 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1783 107),Z2655⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,(R u71 Z1994 71),Z2815⟩,⟨⟨(R u1 Z806 1),(R Z3944 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R Z2300 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1632,(R Z2486 u108 108)⟩,⟨⟨Z391,Z3725,Z391,Z391⟩,⟨Z1176,Z4101,Z1176,Z1176⟩,(R Z1851 u108 108),Z2681⟩,⟨⟨(R u70 Z661 70),Z3883,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,Z2042,(R Z2856 u120 120)⟩,⟨⟨Z868,Z3963,Z868,Z868⟩,Z1516,Z2340,Z3306⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3568,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,(R u65 Z1673 65),Z2583⟩,⟨⟨Z453,Z3769,Z453,Z453⟩,⟨(R u57 Z1225 57),(R Z4119 u120 120),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),(R u54 Z2707 54)⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R u44 Z2132 44),Z3096⟩,⟨⟨Z898,Z3981,Z898,Z898⟩,Z1536,Z2366,Z3331⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3610,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1089 70),Z4066,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2626⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,⟨Z1309,Z4144,Z1309,Z1309⟩,(R Z1952 u118 118),(R u54 Z2762 54)⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,(R Z1450 u61 61),(R u44 Z2236 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z931,Z3999,Z931,Z931⟩,Z1561,Z2392,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,(R Z4019 u76 76),Z975,Z975⟩,(R Z1609 u64 64),(R u44 Z2448 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3665,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2659⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4164 u120 120),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2821⟩,⟨⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R u125 Z2316 125),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,Z1637,(R u57 Z2496 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3735,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1186,Z4106,Z1186,Z1186⟩,Z1863,Z2688⟩,⟨⟨(R u70 Z673 70),Z3895,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R Z2063 u120 120),(R u54 Z2863 54)⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,Z1520,Z2345,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z468 u76 76),Z3778,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1232 57),Z4132,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),Z2719⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z905,Z3985,Z905,Z905⟩,Z1540,Z2371,Z3339⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1100 70),Z4071,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u44 Z540 44),Z3828,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4148,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),(R u54 Z2767 54)⟩,⟨⟨Z758,Z3930,Z758,Z758⟩,(R Z1454 u61 61),(R u44 Z2240 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z939,Z4003,Z939,Z939⟩,Z1566,(R u107 Z2409 107),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z950,(R Z4008 u120 120),Z950,Z950⟩,Z1572,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4076,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2647⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,⟨Z1339,Z4153,Z1339,Z1339⟩,(R u7 Z1976 7),Z2806⟩,⟨⟨(R Z786 u76 76),Z3935,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1483,(R u44 Z2249 44),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3489,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,(R Z4025 u76 76),Z986,Z986⟩,Z1617,Z2469⟩,⟨⟨(R u1 Z373 1),Z3696,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4094,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2664⟩,⟨⟨(R u6 Z641 6),Z3876,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1376,Z2017,Z2844⟩,⟨⟨Z847,Z3954,Z847,Z847⟩,Z1505,Z2332,Z3291⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨(R Z1025 u5 5),Z4042,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨Z428,Z3752,Z428,Z428⟩,⟨Z1200,Z4111,Z1200,Z1200⟩,Z1880,(R Z2696 u120 120)⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,Z1392,(R u57 Z2083 57),(R Z2884 u64 64)⟩,⟨⟨Z884,Z3974,Z884,Z884⟩,Z1529,Z2356,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),(R Z4059 u120 120),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1716,Z2607⟩,⟨⟨Z480,Z3789,Z480,Z480⟩,⟨(R Z1291 u58 58),Z4137,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2755 54)⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1426 u76 76),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z919,Z3990,Z919,Z919⟩,Z1547,Z2380,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3424,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4012,Z956,Z956⟩,Z1582,(R u107 Z2427 107)⟩,⟨⟨(R u71 Z313 71),Z3645,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1774 107),Z2652⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4157,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2812⟩,⟨⟨(R u1 Z798 1),Z3939,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2289,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3500,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z996,(R Z4029 u76 76),Z996,Z996⟩,Z1626,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z383 1),Z3707,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1168,(R Z4098 u120 120),Z1168,Z1168⟩,(R Z1847 u108 108),Z2675⟩,⟨⟨(R u6 Z648 6),Z3880,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,Z2033,(R Z2853 u120 120)⟩,⟨⟨Z860,Z3958,Z860,Z860⟩,Z1512,Z2336,Z3300⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4046,Z1034,Z1034⟩,(R u1 Z1656 1),(R u54 Z2548 54)⟩,⟨⟨Z440,Z3763,Z440,Z440⟩,⟨(R Z1215 u120 120),Z4116,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1890,(R u54 Z2703 54)⟩,⟨⟨(R u7 Z695 7),Z3905,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z894,Z3978,Z894,Z894⟩,Z1533,Z2360,Z3323⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4063,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1724,(R Z2618 u59 59)⟩,⟨⟨(R u107 Z516 107),Z3816,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R Z1295 u58 58),Z4141,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),(R u54 Z2759 54)⟩,⟨⟨(R u71 Z732 71),Z3923,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z926,Z3994,Z926,Z926⟩,Z1553,Z2385,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z4016 u76 76),Z972,Z972⟩,Z1586,(R u44 Z2440 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1786 107),Z2656⟩,⟨⟨Z607,Z3862,Z607,Z607⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,(R u71 Z1997 71),Z2817⟩,⟨⟨(R u1 Z808 1),Z3945,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R Z2301 u61 61),(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3510,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1001,Z4033,Z1001,Z1001⟩,Z1634,(R Z2487 u108 108)⟩,⟨⟨(R u65 Z396 65),Z3729,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,Z1854,Z2682⟩,⟨⟨(R u70 Z664 70),Z3884,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,Z2048,(R Z2857 u120 120)⟩,⟨⟨Z870,Z3965,Z870,Z870⟩,Z1517,Z2341,Z3309⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3569,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1043,Z4050,Z1043,Z1043⟩,(R u65 Z1679 65),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z454,Z3771,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1902 u69 69),(R u54 Z2710 54)⟩,⟨⟨(R u7 Z703 7),Z3909,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R Z2142 u58 58),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z900,Z3982,Z900,Z900⟩,Z1537,Z2367,Z3333⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3611,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1091 70),Z4068,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2627⟩,⟨⟨(R u44 Z531 44),Z3825,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1312,Z4145,Z1312,Z1312⟩,Z1958,(R u54 Z2764 54)⟩,⟨⟨Z749,Z3927,Z749,Z749⟩,(R Z1451 u61 61),(R u44 Z2237 44),(R u125 Z3155 125)⟩,⟨⟨Z933,Z4000,Z933,Z933⟩,Z1562,Z2396,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z4020 u76 76),Z976,Z976⟩,(R Z1610 u64 64),(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3670,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1804 44),Z2660⟩,⟨⟨(R Z630 u69 69),Z3868,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4165,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2823⟩,⟨⟨(R u65 Z824 65),Z3949,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R Z2324 u105 105),(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,Z4037,Z1009,Z1009⟩,Z1638,(R u57 Z2497 57)⟩,⟨⟨Z421,Z3739,Z421,Z421⟩,⟨Z1187,Z4107,Z1187,Z1187⟩,Z1866,Z2689⟩,⟨⟨(R u70 Z674 70),Z3896,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u57 Z2070 57),Z2865⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1522,Z2346,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3575,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1055 u69 69),Z4055,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z469 u76 76),Z3780,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3913,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z907,Z3986,Z907,Z907⟩,Z1541,Z2372,Z3341⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3616,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1105 u118 118),Z4072,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1742,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u44 Z542 44),Z3829,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4149 u120 120),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R u54 Z2768 54)⟩,⟨⟨Z760,(R Z3931 u120 120),Z760,Z760⟩,(R u125 Z1474 125),(R u44 Z2241 44),(R u125 Z3187 125)⟩,⟨⟨Z942,Z4004,Z942,Z942⟩,Z1567,(R u107 Z2413 107),Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4009,Z951,Z951⟩,Z1578,(R u107 Z2420 107)⟩,⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4077,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2648⟩,⟨⟨Z584,Z3837,Z584,Z584⟩,⟨Z1343,(R Z4154 u120 120),Z1343,Z1343⟩,(R u7 Z1977 7),Z2807⟩,⟨⟨(R Z787 u76 76),Z3936,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1484,Z2276,Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z991,(R Z4026 u76 76),Z991,Z991⟩,Z1619,Z2470⟩,⟨⟨(R u1 Z376 1),Z3697,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4095,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2665⟩,⟨⟨(R u6 Z642 6),Z3877,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,Z2019,Z2845⟩,⟨⟨Z849,Z3955,Z849,Z849⟩,Z1508,Z2333,Z3293⟩⟩,⟨⟨⟨Z163,Z3545,Z163,Z163⟩,⟨(R Z1027 u5 5),Z4043,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,⟨(R Z1212 u120 120),Z4112,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1883,(R Z2698 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3902,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,(R Z2086 u43 43),(R u57 Z2926 57)⟩,⟨⟨Z886,Z3975,Z886,Z886⟩,Z1530,Z2357,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4060,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1718,Z2610⟩,⟨⟨(R Z496 u43 43),Z3792,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R Z1292 u58 58),Z4138,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),(R u54 Z2756 54)⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u76 76),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z921,Z3991,Z921,Z921⟩,Z1549,Z2381,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4013,Z962,Z962⟩,Z1583,Z2432⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3651,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1777 107),Z2653⟩,⟨⟨Z599,Z3859,Z599,Z599⟩,⟨(R Z1347 u59 59),(R Z4158 u120 120),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2813⟩,⟨⟨(R u1 Z802 1),Z3942,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R Z2297 u61 61),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,(R Z4030 u76 76),Z998,Z998⟩,Z1628,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z385 1),Z3708,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1170,Z4099,Z1170,Z1170⟩,(R Z1849 u108 108),Z2676⟩,⟨⟨(R u6 Z650 6),Z3881,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,Z2034,(R Z2854 u120 120)⟩,⟨⟨Z863,Z3961,Z863,Z863⟩,Z1513,Z2337,Z3302⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4047,Z1035,Z1035⟩,(R u1 Z1659 1),(R u54 Z2554 54)⟩,⟨⟨Z442,Z3765,Z442,Z442⟩,⟨(R u57 Z1220 57),Z4117,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,(R u54 Z2704 54)⟩,⟨⟨(R u7 Z697 7),Z3906,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,Z2126,Z3052⟩,⟨⟨Z896,(R Z3979 u76 76),Z896,Z896⟩,Z1534,Z2361,Z3327⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3606,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4064,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1725,(R Z2619 u59 59)⟩,⟨⟨(R u107 Z519 107),Z3817,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1306,Z4142,Z1306,Z1306⟩,(R u70 Z1946 70),(R u54 Z2760 54)⟩,⟨⟨Z739,Z3924,Z739,Z739⟩,Z1434,(R u44 Z2234 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z928,Z3997,Z928,Z928⟩,Z1555,Z2386,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z4017 u76 76),Z973,Z973⟩,Z1587,(R u44 Z2442 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3661,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4086 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1789 107),Z2657⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,⟨Z1365,(R Z4162 u120 120),Z1365,Z1365⟩,(R u71 Z1999 71),Z2819⟩,⟨⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R Z2302 u61 61),(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,Z1635,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3730,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z4104,Z1181,Z1181⟩,Z1857,Z2683⟩,⟨⟨(R u70 Z668 70),Z3885,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R Z2060 u120 120),(R u54 Z2860 54)⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1518,Z2342,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3570,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z4051,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z457,Z3775,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4121,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1903 u69 69),Z2712⟩,⟨⟨(R u7 Z704 7),Z3910,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z902,Z3983,Z902,Z902⟩,Z1538,Z2368,Z3335⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z4069,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,Z2630⟩,⟨⟨(R u44 Z534 44),Z3826,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4146,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),(R u54 Z2765 54)⟩,⟨⟨Z751,Z3928,Z751,Z751⟩,(R Z1452 u61 61),(R u44 Z2238 44),Z3158⟩,⟨⟨Z935,Z4001,Z935,Z935⟩,Z1564,Z2398,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R Z4021 u76 76),Z977,Z977⟩,(R Z1612 u64 64),Z2463⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3684,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4090,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,Z2661⟩,⟨⟨Z633,Z3873,Z633,Z633⟩,⟨(R Z1373 u123 123),Z4166,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2004 71),Z2824⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2329,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1013,Z4039,Z1013,Z1013⟩,Z1639,(R u57 Z2499 57)⟩,⟨⟨Z424,Z3742,Z424,Z424⟩,⟨Z1189,Z4108,Z1189,Z1189⟩,Z1869,Z2693⟩,⟨⟨(R u70 Z676 70),Z3897,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u57 Z2072 57),(R u54 Z2871 54)⟩,⟨⟨Z878,(R Z3971 u120 120),Z878,Z878⟩,Z1523,Z2348,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3577,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,Z1705,Z2594⟩,⟨⟨(R Z473 u76 76),Z3784,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u54 (R u6 Z1915 6) 54),Z2742⟩,⟨⟨(R u71 Z720 71),Z3914,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R (R Z2168 u105 105) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z911,Z3987,Z911,Z911⟩,Z1543,Z2374,Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3617,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,(R Z4073 u120 120),Z1110,Z1110⟩,Z1744,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u44 Z543 44),Z3830,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R u54 Z2770 54)⟩,⟨⟨Z761,(R Z3932 u120 120),Z761,Z761⟩,(R Z1475 u89 89),(R u44 Z2242 44),(R u125 Z3188 125)⟩,⟨⟨Z945,Z4005,Z945,Z945⟩,Z1569,(R u107 Z2414 107),Z3410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470466 ok2470466)
